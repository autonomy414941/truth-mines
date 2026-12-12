import TruthMines.SunflowerFreeCapacity.TwoPendantAugmentation

/-!
# New Lower Bound on the Erdős–Szemerédi 3-Sunflower-Free Capacity

Constructs the 28-point two-pendant block `b28Family` (`252,303` sets on `Carrier28`),
attaches two copies of `(b28Family, root28)` as pendants onto the 10-edge `K₅` core
family `f10Family` (`75` sets) via DEGKM opposite-port gluing to form the 62-point
two-ported block `g62Family` (`m = 60` points added per chain step), and proves via
the 2×2 symmetric transfer-matrix theorem `chain_perron_lower_bound`:

* `sunflowerFreeCapacity3_ge_tree62_radical`:
  `((282764720300 : ℝ) + Real.sqrt 57759669485300289993008) ^ ((1 : ℝ) / 60) ≤ sunflowerFreeCapacity3`
* `sunflowerFreeCapacity3_gt_record`:
  `(1567868755905883 : ℝ) / 10 ^ 15 < sunflowerFreeCapacity3`
-/

set_option autoImplicit false

namespace TruthMines.SunflowerFreeCapacity

/-! ## 10-Edge `K₅` Base Family `f10Family` (75 Sets) -/

def f10Masks : List ℕ := [
  15, 113, 126, 187, 189, 190, 215, 219, 231, 237, 246, 311, 315, 343,
  349, 350, 363, 365, 378, 402, 413, 423, 430, 437, 459, 462, 473, 483,
  492, 500, 504, 567, 573, 603, 605, 615, 619, 622, 636, 663, 670, 676,
  683, 691, 717, 718, 725, 730, 745, 754, 760, 795, 798, 813, 814, 822,
  825, 839, 840, 851, 869, 882, 884, 903, 907, 909, 924, 938, 945, 952,
  966, 977, 980, 993, 994
]

def f10Family : Finset (Finset (Fin 10)) :=
  natListToFamily 10 f10Masks

lemma f10_sorted : natStrictlySortedLt (2 ^ 10) f10Masks = true := by
  decide +kernel

theorem f10_isValid : IsValidFamily f10Family :=
  checkSingleNatValid_sound (by decide +kernel)

/-! ## 28-Point Two-Pendant Block `b28Family` (`252,303` Sets) -/

def cTaggedPool : List (ℕ × ℕ) := [
  (0, 1), (3, 16), (29, 2), (30, 16), (45, 16), (46, 16), (47, 4), (55, 12),
  (57, 16), (59, 8), (62, 8), (63, 64), (79, 12), (85, 16), (86, 16), (87, 8),
  (89, 16), (90, 256), (91, 4), (94, 4), (101, 16), (102, 2), (105, 64), (106, 16),
  (107, 8), (109, 8), (114, 16), (115, 4), (117, 4), (119, 256), (120, 16), (123, 2),
  (124, 12), (125, 256), (126, 64), (127, 160), (141, 16), (142, 64), (143, 8), (149, 16),
  (151, 4), (154, 16), (155, 12), (156, 16), (159, 256), (166, 16), (167, 8), (168, 8),
  (171, 4), (175, 2), (177, 16), (178, 16), (179, 160), (181, 8), (182, 4), (185, 4),
  (188, 4), (189, 320), (190, 258), (197, 256), (198, 16), (199, 4), (201, 16), (202, 16),
  (205, 4), (206, 8), (208, 4), (211, 8), (215, 2), (217, 8), (219, 64), (220, 8),
  (221, 64), (222, 2), (223, 160), (225, 16), (227, 12), (228, 16), (231, 64), (234, 4),
  (235, 256), (236, 4), (237, 2), (238, 256), (239, 160), (242, 8), (244, 8), (245, 66),
  (246, 320), (249, 258), (250, 66)
]

def cLists8 (a : Fin 9) : List ℕ :=
  match a.1 with
  | 0 => [
  0
]
  | 1 => [
  29, 102, 123, 175, 190, 215, 222, 237, 245, 249, 250
]
  | 2 => [
  47, 55, 79, 91, 94, 115, 117, 124, 151, 155, 171, 182, 185, 188,
  199, 205, 208, 227, 234, 236
]
  | 3 => [
  55, 59, 62, 79, 87, 107, 109, 124, 143, 155, 167, 168, 181, 206,
  211, 217, 220, 227, 242, 244
]
  | 4 => [
  3, 30, 45, 46, 57, 85, 86, 89, 101, 106, 114, 120, 141, 149,
  154, 156, 166, 177, 178, 198, 201, 202, 225, 228
]
  | 5 => [
  127, 179, 223, 239
]
  | 6 => [
  63, 105, 126, 142, 189, 219, 221, 231, 245, 246, 250
]
  | 7 => [
  127, 179, 223, 239
]
  | _ => [
  90, 119, 125, 159, 189, 190, 197, 235, 238, 246, 249
]

def yTaggedPool : List (ℕ × ℕ) := [
  (0, 1), (63, 4), (111, 4), (116, 4), (127, 2), (142, 4), (187, 4), (189, 4),
  (215, 4), (221, 4), (223, 2), (231, 4), (233, 2), (239, 8), (243, 4), (250, 4),
  (254, 2), (285, 2), (291, 4), (318, 4), (319, 8), (335, 4), (343, 4), (350, 4),
  (365, 4), (375, 2), (377, 4), (378, 4), (379, 2), (381, 8), (407, 4), (411, 4),
  (429, 4), (431, 2), (437, 4), (438, 4), (443, 2), (446, 2), (459, 4), (463, 2),
  (466, 2), (473, 4), (476, 4), (478, 8), (486, 4), (487, 2), (490, 4), (491, 8),
  (492, 4), (497, 4), (501, 2), (502, 8), (508, 2), (543, 4), (567, 4), (570, 2),
  (583, 2), (605, 4), (606, 4), (619, 4), (622, 4), (627, 4), (633, 4), (637, 2),
  (638, 8), (657, 4), (671, 2), (679, 4), (683, 4), (687, 2), (694, 4), (695, 8),
  (700, 4), (701, 2), (715, 4), (717, 4), (726, 4), (730, 4), (731, 2), (733, 8),
  (741, 4), (748, 4), (750, 2), (755, 2), (757, 2), (758, 2), (760, 4), (783, 4),
  (795, 4), (814, 4), (815, 2), (821, 4), (823, 2), (825, 4), (828, 4), (840, 4),
  (847, 8), (851, 4), (853, 4), (859, 2), (862, 2), (869, 4), (870, 4), (871, 8),
  (875, 2), (877, 2), (882, 4), (886, 2), (890, 8), (892, 2), (903, 4), (909, 4),
  (919, 2), (922, 4), (923, 8), (924, 4), (926, 2), (932, 2), (937, 4), (938, 4),
  (942, 8), (946, 4), (947, 2), (953, 2), (963, 4), (966, 4), (973, 2), (974, 2),
  (980, 4), (981, 2), (985, 2), (993, 4), (995, 2), (1002, 2), (1004, 8), (1008, 4),
  (1009, 8), (1016, 2)
]

def yLists10 (a : Fin 4) : List ℕ :=
  match a.1 with
  | 0 => [
  0
]
  | 1 => [
  127, 223, 233, 254, 285, 375, 379, 431, 443, 446, 463, 466, 487, 501,
  508, 570, 583, 637, 671, 687, 701, 731, 750, 755, 757, 758, 815, 823,
  859, 862, 875, 877, 886, 892, 919, 926, 932, 947, 953, 973, 974, 981,
  985, 995, 1002, 1016
]
  | 2 => [
  63, 111, 116, 142, 187, 189, 215, 221, 231, 243, 250, 291, 318, 335,
  343, 350, 365, 377, 378, 407, 411, 429, 437, 438, 459, 473, 476, 486,
  490, 492, 497, 543, 567, 605, 606, 619, 622, 627, 633, 657, 679, 683,
  694, 700, 715, 717, 726, 730, 741, 748, 760, 783, 795, 814, 821, 825,
  828, 840, 851, 853, 869, 870, 882, 903, 909, 922, 924, 937, 938, 946,
  963, 966, 980, 993, 1008
]
  | _ => [
  239, 319, 381, 478, 491, 502, 638, 695, 733, 847, 871, 890, 923, 942,
  1004, 1009
]

def dddYCert (a₁ a₂ a₃ : Fin 4) : Bool :=
  let idx : UInt64 := (a₁.1 * 16 + a₂.1 * 4 + a₃.1).toUInt64
  (((459484536678383616 : UInt64) >>> idx) &&& 1) == 1

def lowYWord (a₁ : Fin 4) : UInt64 :=
  match a₁.1 with
  | 0 => (1125917086982689 : UInt64)
  | 1 => (18023195140423688 : UInt64)
  | 2 => (288266797541490696 : UInt64)
  | _ => (1152930300708257800 : UInt64)

def lowYCert (a₁ a₂ a₃ : Fin 4) : UInt8 :=
  let sh : UInt64 := ((a₂.1 * 4 + a₃.1) * 4).toUInt64
  (((lowYWord a₁) >>> sh) &&& 15).toUInt8

def dddCLo (a₁ : Fin 9) : UInt64 :=
  match a₁.1 with
  | 0 => (1927371816960 : UInt64)
  | 1 => (1694373599580946432 : UInt64)
  | 2 => (8037763975291594772 : UInt64)
  | 3 => (6315136840130359320 : UInt64)
  | 4 => (8046196404176025628 : UInt64)
  | 5 => (360310960905795584 : UInt64)
  | 6 => (4792564386943777792 : UInt64)
  | 7 => (360310960905795584 : UInt64)
  | _ => (6269872595160153088 : UInt64)

def dddCHi (a₁ : Fin 9) : UInt64 :=
  match a₁.1 with
  | 0 => (0 : UInt64)
  | 1 => (73230 : UInt64)
  | 2 => (89647 : UInt64)
  | 3 => (65167 : UInt64)
  | 4 => (65191 : UInt64)
  | 5 => (6144 : UInt64)
  | 6 => (89098 : UInt64)
  | 7 => (6144 : UInt64)
  | _ => (17932 : UInt64)

def dddCCert (a₁ a₂ a₃ : Fin 9) : Bool :=
  let pos : ℕ := a₂.1 * 9 + a₃.1
  if pos < 64 then
    (((dddCLo a₁) >>> pos.toUInt64) &&& 1) == 1
  else
    (((dddCHi a₁) >>> (pos - 64).toUInt64) &&& 1) == 1

def lowCRow (a₁ a₂ : Fin 9) : UInt64 :=
  match a₁.1 with
  | 0 => match a₂.1 with
    | 0 => (9162596897 : UInt64)
    | 1 => (4 : UInt64)
    | 2 => (4 : UInt64)
    | 3 => (4 : UInt64)
    | 4 => (4 : UInt64)
    | 5 => (4 : UInt64)
    | 6 => (4 : UInt64)
    | 7 => (4 : UInt64)
    | _ => (4 : UInt64)
  | 1 => match a₂.1 with
    | 0 => (8 : UInt64)
    | 1 => (13474201616 : UInt64)
    | 2 => (2048 : UInt64)
    | 3 => (32768 : UInt64)
    | 4 => (524288 : UInt64)
    | 5 => (64 : UInt64)
    | 6 => (150995024 : UInt64)
    | 7 => (64 : UInt64)
    | _ => (38654705744 : UInt64)
  | 2 => match a₂.1 with
    | 0 => (8 : UInt64)
    | 1 => (1024 : UInt64)
    | 2 => (9162469664 : UInt64)
    | 3 => (9162495232 : UInt64)
    | 4 => (524288 : UInt64)
    | 5 => (17408 : UInt64)
    | 6 => (17408 : UInt64)
    | 7 => (17408 : UInt64)
    | _ => (34359755776 : UInt64)
  | 3 => match a₂.1 with
    | 0 => (8 : UInt64)
    | 1 => (16384 : UInt64)
    | 2 => (9162479872 : UInt64)
    | 3 => (9162461984 : UInt64)
    | 4 => (524288 : UInt64)
    | 5 => (17408 : UInt64)
    | 6 => (134235136 : UInt64)
    | 7 => (17408 : UInt64)
    | _ => (17408 : UInt64)
  | 4 => match a₂.1 with
    | 0 => (8 : UInt64)
    | 1 => (262144 : UInt64)
    | 2 => (262144 : UInt64)
    | 3 => (262144 : UInt64)
    | 4 => (9162531360 : UInt64)
    | 5 => (262144 : UInt64)
    | 6 => (262144 : UInt64)
    | 7 => (262144 : UInt64)
    | _ => (262144 : UInt64)
  | 5 => match a₂.1 with
    | 0 => (8 : UInt64)
    | 1 => (128 : UInt64)
    | 2 => (34816 : UInt64)
    | 3 => (34816 : UInt64)
    | 4 => (524288 : UInt64)
    | 5 => (269484032 : UInt64)
    | 6 => (134217728 : UInt64)
    | 7 => (269484032 : UInt64)
    | _ => (34359738368 : UInt64)
  | 6 => match a₂.1 with
    | 0 => (8 : UInt64)
    | 1 => (83886224 : UInt64)
    | 2 => (34816 : UInt64)
    | 3 => (67143680 : UInt64)
    | 4 => (524288 : UInt64)
    | 5 => (67108864 : UInt64)
    | 6 => (13440655408 : UInt64)
    | 7 => (67108864 : UInt64)
    | _ => (38738591744 : UInt64)
  | 7 => match a₂.1 with
    | 0 => (8 : UInt64)
    | 1 => (128 : UInt64)
    | 2 => (34816 : UInt64)
    | 3 => (34816 : UInt64)
    | 4 => (524288 : UInt64)
    | 5 => (269484032 : UInt64)
    | 6 => (134217728 : UInt64)
    | 7 => (269484032 : UInt64)
    | _ => (34359738368 : UInt64)
  | _ => match a₂.1 with
    | 0 => (8 : UInt64)
    | 1 => (21474836624 : UInt64)
    | 2 => (17179904000 : UInt64)
    | 3 => (34816 : UInt64)
    | 4 => (524288 : UInt64)
    | 5 => (17179869184 : UInt64)
    | 6 => (21625831424 : UInt64)
    | 7 => (17179869184 : UInt64)
    | _ => (4884267568 : UInt64)

def lowCCert (a₁ a₂ a₃ : Fin 9) : UInt8 :=
  (((lowCRow a₁ a₂) >>> (a₃.1 * 4).toUInt64) &&& 15).toUInt8

def b28Blocks (b : Fin 10) : Fin 9 × Fin 4 × Fin 4 :=
  match b.1 with
  | 0 => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩)
  | 1 => (⟨2, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)
  | 2 => (⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
  | 3 => (⟨4, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
  | 4 => (⟨5, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)
  | 5 => (⟨6, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
  | 6 => (⟨7, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  | 7 => (⟨8, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  | 8 => (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩)
  | _ => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩)

def b28Family : Finset (Finset Carrier28) :=
  factoredNatFamily cLists8 yLists10 b28Blocks

theorem b28_isValid : IsValidFamily b28Family :=
  checkFactored28NatValid_sound
    (poolC := cTaggedPool) (lowC := lowCCert) (dddC := dddCCert)
    (poolY := yTaggedPool) (lowY := lowYCert) (dddY := dddYCert)
    (by decide +kernel)

private lemma b28_disjoint_sorted :
    checkFactoredNatDisjointAndSorted cLists8 yLists10 b28Blocks = true := by
  decide +kernel

abbrev root28 : Carrier28 := Sum.inl 0

theorem b28_root_mem_card :
    (b28Family.filter (fun S => root28 ∈ S)).card = 153595 := by
  have hfg : b28Family.filter (fun S => root28 ∈ S) =
      b28Family.filter (fun S => (0 : Fin 8) ∈ corePull S) := by
    apply Finset.filter_congr
    intro S _
    simp [root28]
  rw [hfg]
  unfold b28Family
  rw [factoredNatFamily_filter_core_card b28_disjoint_sorted
    (fun c => (0 : Fin 8) ∈ c) (fun m => m.testBit 0)
    (fun _ m _ => by simp)]
  decide +kernel

theorem b28_root_not_mem_card :
    (b28Family.filter (fun S => root28 ∉ S)).card = 98708 := by
  have hfg : b28Family.filter (fun S => root28 ∉ S) =
      b28Family.filter (fun S => (0 : Fin 8) ∉ corePull S) := by
    apply Finset.filter_congr
    intro S _
    simp [root28]
  rw [hfg]
  unfold b28Family
  rw [factoredNatFamily_filter_core_card b28_disjoint_sorted
    (fun c => (0 : Fin 8) ∉ c) (fun m => !m.testBit 0)
    (fun _ m _ => by simp)]
  decide +kernel

/-! ## 62-Point Recursive Two-Pendant Tree Block `g62Family` (`m = 60`) -/

abbrev e1_10 : Fin 10 := 2

def y0_10 : {y : Fin 10 // y ≠ e1_10} := ⟨0, by decide⟩
def y1_10 : {y : Fin 10 // y ≠ e1_10} := ⟨1, by decide⟩
def y3_10 : {y : Fin 10 // y ≠ e1_10} := ⟨3, by decide⟩

abbrev Carrier36 : Type := {x : Carrier28 // x ≠ root28} ⊕ {y : Fin 10 // y ≠ e1_10}

instance instDecidableEqCarrier36 : DecidableEq Carrier36 :=
  instDecidableEqSum

def g36Family : Finset (Finset Carrier36) :=
  degkmGlue b28Family root28 f10Family e1_10

def e2_36 : Carrier36 := Sum.inr y3_10
def p_36 : {z : Carrier36 // z ≠ e2_36} :=
  ⟨Sum.inr y0_10, fun h => by cases h⟩
def q_36 : {z : Carrier36 // z ≠ e2_36} :=
  ⟨Sum.inr y1_10, fun h => by cases h⟩

instance instDecidableEqSub36 : DecidableEq {z : Carrier36 // z ≠ e2_36} :=
  Subtype.instDecidableEq

abbrev Carrier62 : Type := {x : Carrier28 // x ≠ root28} ⊕ {z : Carrier36 // z ≠ e2_36}

instance instDecidableEqCarrier62 : DecidableEq Carrier62 :=
  instDecidableEqSum

def g62Family : Finset (Finset Carrier62) :=
  degkmGlue b28Family root28 g36Family e2_36

def p62 : Carrier62 := Sum.inr p_36
def q62 : Carrier62 := Sum.inr q_36

lemma p62_ne_q62 : p62 ≠ q62 := by
  intro h
  have h1 : p_36.1 = q_36.1 := congrArg Subtype.val (Sum.inr.inj h)
  have h2 : y0_10.1 = y1_10.1 := congrArg Subtype.val (Sum.inr.inj h1)
  exact absurd h2 (by decide)

theorem g62_isValid : IsValidFamily g62Family :=
  degkmGlue_isValid b28_isValid (degkmGlue_isValid b28_isValid f10_isValid)

lemma carrier62_card : Fintype.card Carrier62 = 60 + 2 := by
  have hc28 : Fintype.card Carrier28 = 28 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have h1 : Fintype.card {x : Carrier28 // x ≠ root28} + 1 = Fintype.card Carrier28 :=
    card_subtype_ne_add_one root28
  have h2 : Fintype.card {y : Fin 10 // y ≠ e1_10} + 1 = Fintype.card (Fin 10) :=
    card_subtype_ne_add_one e1_10
  rw [hc28] at h1
  rw [Fintype.card_fin] at h2
  have hc36 : Fintype.card Carrier36 = 36 := by
    rw [Fintype.card_sum]
    omega
  have h3 : Fintype.card {z : Carrier36 // z ≠ e2_36} + 1 = Fintype.card Carrier36 :=
    card_subtype_ne_add_one e2_36
  rw [hc36] at h3
  rw [Fintype.card_sum]
  omega

def matchProp (b : Bool) (P : Prop) : Prop :=
  if b then P else ¬ P

instance (b : Bool) (P : Prop) [Decidable P] : Decidable (matchProp b P) := by
  unfold matchProp; cases b <;> infer_instance

private lemma f10_quad_card (b2 b3 bp bq : Bool) :
    (f10Family.filter (fun F =>
      matchProp b2 ((2 : Fin 10) ∈ F) ∧
      matchProp b3 ((3 : Fin 10) ∈ F) ∧
      matchProp bp ((0 : Fin 10) ∈ F) ∧
      matchProp bq ((1 : Fin 10) ∈ F))).card =
    (f10Masks.filter (fun m =>
      (m.testBit 2 == b2) && (m.testBit 3 == b3) &&
      (m.testBit 0 == bp) && (m.testBit 1 == bq))).length := by
  unfold f10Family
  apply natListToFamily_filter_card f10_sorted
  intro m _
  cases b2 <;> cases b3 <;> cases bp <;> cases bq <;>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.eq_false_iff, ne_eq,
      matchProp, mem_natSet] <;> tauto

private lemma g36_triple_card (b3 bp bq : Bool) :
    (g36Family.filter (fun T =>
      matchProp b3 (e2_36 ∈ T) ∧
      matchProp bp (p_36.1 ∈ T) ∧
      matchProp bq (q_36.1 ∈ T))).card =
    153595 * (f10Masks.filter (fun m =>
      (m.testBit 2 == false) && (m.testBit 3 == b3) &&
      (m.testBit 0 == bp) && (m.testBit 1 == bq))).length +
    98708 * (f10Masks.filter (fun m =>
      (m.testBit 2 == true) && (m.testBit 3 == b3) &&
      (m.testBit 0 == bp) && (m.testBit 1 == bq))).length := by
  have hfg : g36Family.filter (fun T =>
      matchProp b3 (e2_36 ∈ T) ∧ matchProp bp (p_36.1 ∈ T) ∧ matchProp bq (q_36.1 ∈ T)) =
      (degkmGlue b28Family root28 f10Family e1_10).filter (fun T =>
        matchProp b3 (y3_10 ∈ inrPull T) ∧
        matchProp bp (y0_10 ∈ inrPull T) ∧
        matchProp bq (y1_10 ∈ inrPull T)) := by
    unfold g36Family
    apply Finset.filter_congr
    intro T _
    dsimp only [e2_36, p_36, q_36]
    simp only [mem_inrPull]
  rw [hfg, degkmGlue_right_pred_card root28 f10Family e1_10
    (fun S' => matchProp b3 (y3_10 ∈ S') ∧ matchProp bp (y0_10 ∈ S') ∧ matchProp bq (y1_10 ∈ S'))
    b28_isValid.1, b28_root_mem_card, b28_root_not_mem_card]
  have hc0 : (f10Family.filter (fun F => e1_10 ∉ F ∧
      (matchProp b3 (y3_10 ∈ restrictNe e1_10 F) ∧
       matchProp bp (y0_10 ∈ restrictNe e1_10 F) ∧
       matchProp bq (y1_10 ∈ restrictNe e1_10 F)))) =
    f10Family.filter (fun F =>
      matchProp false ((2 : Fin 10) ∈ F) ∧ matchProp b3 ((3 : Fin 10) ∈ F) ∧
      matchProp bp ((0 : Fin 10) ∈ F) ∧ matchProp bq ((1 : Fin 10) ∈ F)) := by
    apply Finset.filter_congr
    intro F _
    simp only [mem_restrictNe]
    rfl
  have hc1 : (f10Family.filter (fun F => e1_10 ∈ F ∧
      (matchProp b3 (y3_10 ∈ restrictNe e1_10 F) ∧
       matchProp bp (y0_10 ∈ restrictNe e1_10 F) ∧
       matchProp bq (y1_10 ∈ restrictNe e1_10 F)))) =
    f10Family.filter (fun F =>
      matchProp true ((2 : Fin 10) ∈ F) ∧ matchProp b3 ((3 : Fin 10) ∈ F) ∧
      matchProp bp ((0 : Fin 10) ∈ F) ∧ matchProp bq ((1 : Fin 10) ∈ F)) := by
    apply Finset.filter_congr
    intro F _
    simp only [mem_restrictNe]
    rfl
  rw [hc0, hc1, f10_quad_card, f10_quad_card]

private lemma g62_pair_card (bp bq : Bool) :
    (g62Family.filter (fun S => matchProp bp (p62 ∈ S) ∧ matchProp bq (q62 ∈ S))).card =
    153595 * (153595 * (f10Masks.filter (fun m =>
        (m.testBit 2 == false) && (m.testBit 3 == false) &&
        (m.testBit 0 == bp) && (m.testBit 1 == bq))).length +
      98708 * (f10Masks.filter (fun m =>
        (m.testBit 2 == true) && (m.testBit 3 == false) &&
        (m.testBit 0 == bp) && (m.testBit 1 == bq))).length) +
    98708 * (153595 * (f10Masks.filter (fun m =>
        (m.testBit 2 == false) && (m.testBit 3 == true) &&
        (m.testBit 0 == bp) && (m.testBit 1 == bq))).length +
      98708 * (f10Masks.filter (fun m =>
        (m.testBit 2 == true) && (m.testBit 3 == true) &&
        (m.testBit 0 == bp) && (m.testBit 1 == bq))).length) := by
  have hfg : g62Family.filter (fun S => matchProp bp (p62 ∈ S) ∧ matchProp bq (q62 ∈ S)) =
      (degkmGlue b28Family root28 g36Family e2_36).filter (fun S =>
        matchProp bp (p_36 ∈ inrPull S) ∧ matchProp bq (q_36 ∈ inrPull S)) := by
    unfold g62Family
    apply Finset.filter_congr
    intro S _
    dsimp only [p62, q62]
    simp only [mem_inrPull]
  rw [hfg, degkmGlue_right_pred_card root28 g36Family e2_36
    (fun S' => matchProp bp (p_36 ∈ S') ∧ matchProp bq (q_36 ∈ S'))
    b28_isValid.1, b28_root_mem_card, b28_root_not_mem_card]
  have hc0 : (g36Family.filter (fun T => e2_36 ∉ T ∧
      (matchProp bp (p_36 ∈ restrictNe e2_36 T) ∧
       matchProp bq (q_36 ∈ restrictNe e2_36 T)))) =
    g36Family.filter (fun T =>
      matchProp false (e2_36 ∈ T) ∧ matchProp bp (p_36.1 ∈ T) ∧ matchProp bq (q_36.1 ∈ T)) := by
    apply Finset.filter_congr
    intro T _
    simp only [mem_restrictNe]
    rfl
  have hc1 : (g36Family.filter (fun T => e2_36 ∈ T ∧
      (matchProp bp (p_36 ∈ restrictNe e2_36 T) ∧
       matchProp bq (q_36 ∈ restrictNe e2_36 T)))) =
    g36Family.filter (fun T =>
      matchProp true (e2_36 ∈ T) ∧ matchProp bp (p_36.1 ∈ T) ∧ matchProp bq (q_36.1 ∈ T)) := by
    apply Finset.filter_congr
    intro T _
    simp only [mem_restrictNe]
    rfl
  rw [hc0, hc1, g36_triple_card, g36_triple_card]

lemma g62_port_01_card :
    (g62Family.filter (fun S => p62 ∉ S ∧ q62 ∈ S)).card = 282764720300 := by
  change (g62Family.filter (fun S => matchProp false (p62 ∈ S) ∧ matchProp true (q62 ∈ S))).card = _
  rw [g62_pair_card]
  decide +kernel

lemma g62_port_10_card :
    (g62Family.filter (fun S => p62 ∈ S ∧ q62 ∉ S)).card = 282764720300 := by
  change (g62Family.filter (fun S => matchProp true (p62 ∈ S) ∧ matchProp false (q62 ∈ S))).card = _
  rw [g62_pair_card]
  decide +kernel

lemma g62_port_00_card :
    (g62Family.filter (fun S => p62 ∉ S ∧ q62 ∉ S)).card = 150518249872 := by
  change (g62Family.filter (fun S => matchProp false (p62 ∈ S) ∧ matchProp false (q62 ∈ S))).card = _
  rw [g62_pair_card]
  decide +kernel

lemma g62_port_11_card :
    (g62Family.filter (fun S => p62 ∈ S ∧ q62 ∈ S)).card = 383738646539 := by
  change (g62Family.filter (fun S => matchProp true (p62 ∈ S) ∧ matchProp true (q62 ∈ S))).card = _
  rw [g62_pair_card]
  decide +kernel

/-! ## Headline World-Record Lower Bounds on `sunflowerFreeCapacity3` -/

/-- Exact radical lower bound on the Erdős–Szemerédi 3-sunflower-free capacity `μ₃^S`
from the iterated 62-point recursive two-pendant tree chain (`m = 60`). -/
theorem sunflowerFreeCapacity3_ge_tree62_radical :
    ((282764720300 : ℝ) + Real.sqrt (57759669485300289993008 : ℝ)) ^ ((1 : ℝ) / (60 : ℝ)) ≤
      sunflowerFreeCapacity3 := by
  have h := chain_perron_lower_bound (m := 60)
    (A := 282764720300) (B := 150518249872) (C := 383738646539)
    (by norm_num) carrier62_card g62Family g62_isValid p62 q62 p62_ne_q62
    g62_port_01_card g62_port_10_card g62_port_00_card g62_port_11_card
    (by norm_num) (by norm_num)
  push_cast at h
  have hmul : (150518249872 : ℝ) * (383738646539 : ℝ) = 57759669485300289993008 := by
    norm_num
  rw [hmul] at h
  exact h

/-- Explicit rational world-record lower bound `μ₃^S > 1.567868755905883` on the
Erdős–Szemerédi 3-sunflower-free capacity. -/
theorem sunflowerFreeCapacity3_gt_record :
    (1567868755905883 : ℝ) / (10 : ℝ) ^ 15 < sunflowerFreeCapacity3 := by
  have hrad := sunflowerFreeCapacity3_ge_tree62_radical
  set L : ℝ := (523097134853884699227919667883 : ℝ) / (10 : ℝ) ^ 18
  set D : ℝ := (57759669485300289993008 : ℝ)
  set A : ℝ := (282764720300 : ℝ)
  set r : ℝ := (1567868755905883 : ℝ) / (10 : ℝ) ^ 15
  have hsq : (L - A) * (L - A) ≤ D := by
    dsimp [L, A, D]; norm_num
  have hsqrt_ge : L - A ≤ Real.sqrt D := by
    by_contra hnot
    have hlt : Real.sqrt D < L - A := lt_of_not_ge hnot
    have hnn : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    have hmul : Real.sqrt D * Real.sqrt D < (L - A) * (L - A) :=
      mul_lt_mul'' hlt hlt hnn hnn
    rw [Real.mul_self_sqrt (by dsimp [D]; norm_num)] at hmul
    linarith
  have hL_le : L ≤ A + Real.sqrt D := by linarith
  have hr60 : r ^ (60 : ℕ) < L := by
    dsimp [r, L]; norm_num
  have hr_lt : r < (A + Real.sqrt D) ^ ((1 : ℝ) / (60 : ℝ)) := by
    by_contra hnot
    have hle : (A + Real.sqrt D) ^ ((1 : ℝ) / (60 : ℝ)) ≤ r := le_of_not_gt hnot
    have hbase_nn : 0 ≤ A + Real.sqrt D := by
      have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
      dsimp [A]; linarith
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hbase_nn _) hle 60
    have hLHS : ((A + Real.sqrt D) ^ ((1 : ℝ) / (60 : ℝ))) ^ (60 : ℕ) = A + Real.sqrt D := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
      norm_num
    rw [hLHS] at hp
    linarith
  exact lt_of_lt_of_le hr_lt hrad

end TruthMines.SunflowerFreeCapacity
