module

public import TruthMines.Results.Evasiveness10Vertices.Statement.Level1
public import TruthMines.Results.Evasiveness10Vertices.GraphComplex

/-!
# Refutation Data for `level1`
-/

@[expose] public section

namespace TruthMines.Results.Evasiveness10Vertices

/-- The conditions of the certificate, as `Certificate.conditions` computes them. -/
def level1Conditions : List Cond :=
  [.eq 1 [(1, 0)], .eq 0 [(1, 1)], .le 2 37, .le 2 104, .le 3 120, .le 4 112, .le 6 41, .le 6 114,
  .le 7 5, .le 8 48, .le 8 111, .le 9 142, .le 10 72, .le 17 77, .le 17 128, .le 17 185, .le 17 190,
  .le 18 126, .le 19 27, .le 21 28, .le 22 29, .le 22 162, .le 23 22, .le 23 30, .le 23 114,
  .le 23 166, .le 24 173, .le 24 190, .le 24 194, .le 25 34, .le 26 121, .le 26 152, .le 27 72,
  .le 28 19, .le 29 19, .le 30 20, .le 30 21, .le 31 20, .le 31 81, .le 31 112, .le 31 195,
  .le 32 178, .le 33 52, .le 33 77, .le 33 127, .le 34 28, .le 34 166, .le 34 179, .le 35 23,
  .le 35 25, .le 36 106, .le 37 147, .le 38 86, .le 38 110, .le 38 186, .le 40 19, .le 41 18,
  .le 42 51, .le 43 39, .le 43 187, .le 44 62, .le 44 69, .le 44 148, .le 45 43, .le 45 63,
  .le 45 177, .le 46 89, .le 47 146, .le 48 114, .le 48 150, .le 49 153, .le 50 48, .le 50 81,
  .le 50 118, .le 50 156, .le 51 39, .le 52 40, .le 52 41, .le 52 51, .le 53 51, .le 54 52,
  .le 54 53, .le 55 51, .le 55 148, .le 55 196, .le 55 199, .le 56 8, .le 57 55, .le 57 154,
  .le 60 58, .le 60 133, .le 60 136, .le 60 177, .le 62 21, .le 62 161, .le 62 178, .le 62 182,
  .le 63 61, .le 64 163, .le 64 193, .le 66 10, .le 66 18, .le 66 73, .le 66 150, .le 68 66,
  .le 68 74, .le 69 75, .le 69 91, .le 70 69, .le 70 77, .le 70 151, .le 71 17, .le 71 170,
  .le 72 37, .le 73 58, .le 73 126, .le 73 153, .le 74 49, .le 74 73, .le 74 124, .le 75 61,
  .le 76 62, .le 77 63, .le 77 75, .le 77 166, .le 78 64, .le 79 65, .le 80 48, .le 80 66,
  .le 80 98, .le 80 118, .le 80 179, .le 81 67, .le 82 68, .le 82 80, .le 82 200, .le 83 95,
  .le 84 158, .le 85 70, .le 85 83, .le 85 132, .le 85 140, .le 85 157, .le 86 47, .le 86 126,
  .le 86 189, .le 88 87, .le 89 55, .le 89 127, .le 89 197, .le 93 92, .le 94 63, .le 94 93,
  .le 96 119, .le 97 130, .le 98 90, .le 99 98, .le 100 60, .le 100 135, .le 101 100, .le 102 94,
  .le 103 99, .le 103 112, .le 103 138, .le 104 97, .le 104 147, .le 105 19, .le 105 43, .le 105 63,
  .le 105 118, .le 105 172, .le 105 195, .le 106 108, .le 107 21, .le 107 105, .le 107 109,
  .le 109 28, .le 109 45, .le 111 7, .le 111 21, .le 111 92, .le 111 109, .le 112 2, .le 112 172,
  .le 113 55, .le 114 112, .le 114 116, .le 115 54, .le 116 49, .le 117 57, .le 118 116,
  .le 118 168, .le 119 8, .le 119 170, .le 120 131, .le 121 69, .le 121 134, .le 121 182,
  .le 121 184, .le 122 121, .le 122 183, .le 122 185, .le 124 27, .le 124 133, .le 125 9,
  .le 125 122, .le 125 139, .le 127 10, .le 127 32, .le 128 86, .le 129 70, .le 129 89, .le 132 131,
  .le 133 3, .le 133 132, .le 135 58, .le 135 137, .le 136 120, .le 136 134, .le 137 92,
  .le 137 132, .le 137 136, .le 138 140, .le 139 83, .le 139 138, .le 139 191, .le 140 95,
  .le 141 139, .le 142 83, .le 142 121, .le 142 140, .le 142 188, .le 143 58, .le 143 142,
  .le 144 125, .le 144 143, .le 145 96, .le 147 59, .le 148 58, .le 148 149, .le 149 43,
  .le 150 151, .le 151 36, .le 152 44, .le 152 70, .le 152 154, .le 152 174, .le 153 27,
  .le 154 148, .le 154 155, .le 155 45, .le 155 77, .le 155 112, .le 155 149, .le 156 150,
  .le 156 157, .le 157 38, .le 157 49, .le 157 151, .le 158 119, .le 159 46, .le 161 22, .le 161 28,
  .le 161 39, .le 161 66, .le 162 67, .le 163 161, .le 164 79, .le 164 160, .le 165 34, .le 165 161,
  .le 166 81, .le 166 162, .le 166 164, .le 167 165, .le 168 67, .le 168 169, .le 170 32,
  .le 170 171, .le 171 22, .le 171 93, .le 171 111, .le 171 155, .le 174 148, .le 174 175,
  .le 175 20, .le 175 105, .le 175 114, .le 178 22, .le 178 63, .le 178 187, .le 179 24, .le 179 81,
  .le 179 195, .le 180 48, .le 181 197, .le 182 10, .le 182 123, .le 182 187, .le 183 124,
  .le 183 182, .le 184 123, .le 184 194, .le 185 81, .le 185 124, .le 185 184, .le 185 199,
  .le 187 61, .le 188 38, .le 188 182, .le 188 196, .le 190 86, .le 190 176, .le 191 38,
  .le 191 199, .le 192 21, .le 192 118, .le 192 178, .le 193 32, .le 193 183, .le 194 79,
  .le 196 36, .le 196 90, .le 196 136, .le 196 187, .le 197 10, .le 197 32, .le 198 181,
  .le 199 133, .le 200 50, .le 200 179, .le 200 185, .le 200 191, .le 201 55,
  .eq 0 [(-1, 1), (2, 33), (2, 35), (-2, 30), (-2, 31), (-1, 34), (2, 28), (-1, 32), (2, 29), (-1, 27), (1, 26), (-2, 23), (-2, 25), (2, 20), (2, 21), (1, 24), (-2, 18), (1, 22), (-2, 19), (1, 0)],
  .eq 0 [(-1, 1), (1, 57), (1, 56), (-1, 55), (2, 54), (-2, 53), (-2, 52), (2, 51), (-1, 50), (1, 49), (1, 48), (-1, 47), (1, 46), (-1, 45), (-1, 44), (1, 43), (-2, 42), (2, 41), (2, 40), (-2, 39), (1, 38), (-1, 37), (-1, 36), (1, 0)],
  .eq 0 [(1, 1), (-1, 85), (-1, 82), (1, 81), (-1, 78), (1, 77), (1, 74), (-1, 27), (-1, 71), (1, 70), (1, 68), (-1, 67), (1, 64), (-1, 63), (-1, 60), (1, 59)],
  .eq 0 [(1, 1), (-2, 8), (-1, 9), (2, 7), (0, 6), (2, 4), (0, 5), (-2, 2), (-1, 3), (1, 0)],
  .eq 0 [(1, 1), (-2, 89), (-1, 26), (2, 88), (-1, 34), (2, 87), (1, 24), (-2, 86), (1, 32), (-1, 22), (-1, 27), (1, 0)],
  .eq 0 [(1, 1), (-2, 33), (-1, 26), (2, 52), (-1, 34), (2, 41), (1, 24), (-2, 18), (1, 32), (-1, 22), (-1, 27), (1, 0)],
  .eq 0 [(-1, 1), (3, 102), (-3, 101), (1, 103), (-3, 99), (3, 98), (1, 100), (-1, 97), (1, 96), (-3, 94), (3, 93), (-1, 95), (3, 91), (-3, 90), (-1, 92), (1, 0)],
  .eq 0 [(-1, 1), (1, 96), (1, 103), (-1, 95), (1, 100), (-1, 92), (-1, 97), (1, 0)],
  .eq 0 [(-1, 1), (1, 119), (1, 50), (-1, 118), (1, 56), (-1, 117), (-1, 48), (1, 116), (1, 115), (-1, 57), (-1, 114), (1, 49), (-1, 113), (1, 55), (1, 112), (-1, 47), (1, 46), (-1, 111), (-1, 38), (1, 110), (-1, 44), (1, 109), (1, 36), (-1, 108), (-1, 107), (1, 45), (1, 106), (-1, 37), (1, 105), (-1, 43), (-1, 104), (1, 0)],
  .eq 0 [(1, 1), (-2, 125), (1, 85), (-1, 74), (2, 124), (-1, 27), (-1, 71), (2, 122), (-1, 70), (1, 60), (-2, 3), (1, 59)],
  .eq 0 [(1, 84), (-2, 9), (1, 83), (-1, 73), (2, 123), (-1, 72), (-1, 26), (2, 121), (-1, 69), (1, 58), (-2, 120), (1, 0)],
  .eq 0 [(1, 1), (-1, 57), (-1, 56), (1, 55), (-1, 50), (1, 49), (1, 48), (-1, 47), (-1, 46), (1, 45), (1, 44), (-1, 43), (1, 38), (-1, 37), (-1, 36), (1, 0)],
  .eq 0 [(-1, 1), (1, 8), (1, 9), (-1, 7), (1, 4), (-1, 3), (-1, 2), (1, 0)],
  .eq 0 [(-1, 1), (2, 6), (1, 9), (-2, 5), (-1, 3), (1, 0)],
  .mod 2 0 [(-1, 1), (1, 32), (1, 26), (-1, 22), (1, 34), (-1, 27), (-1, 24), (1, 0)],
  .eq 0 [(1, 1), (-1, 145), (-1, 144), (1, 9), (-1, 141), (1, 85), (1, 103), (-1, 140), (-1, 100), (1, 137), (1, 60), (-1, 136), (1, 133), (-1, 132), (-1, 97), (1, 59)],
  .eq 0 [(1, 84), (-1, 96), (-1, 143), (1, 142), (-1, 139), (1, 83), (1, 138), (-1, 95), (-1, 135), (1, 92), (1, 58), (-1, 134), (1, 3), (-1, 131), (-1, 130), (1, 0)],
  .eq 0 [(-1, 1), (1, 159), (1, 158), (-1, 46), (1, 50), (-1, 157), (-1, 156), (1, 38), (1, 57), (-1, 155), (-1, 154), (1, 45), (-1, 49), (1, 27), (1, 153), (-1, 37), (1, 56), (-1, 152), (-1, 26), (1, 44), (-1, 48), (1, 151), (1, 150), (-1, 36), (-1, 55), (1, 149), (1, 148), (-1, 43), (1, 47), (-1, 147), (-1, 146), (1, 0)],
  .mod 2 0 [(-1, 1), (1, 159), (1, 158), (-1, 46), (1, 50), (-1, 157), (-1, 156), (1, 38), (1, 57), (-1, 155), (-1, 154), (1, 45), (-1, 49), (1, 27), (1, 153), (-1, 37), (1, 56), (-1, 152), (-1, 26), (1, 44), (-1, 48), (1, 151), (1, 150), (-1, 36), (-1, 55), (1, 149), (1, 148), (-1, 43), (1, 47), (-1, 147), (-1, 146), (1, 0)],
  .eq 0 [(1, 1), (-1, 85), (-1, 71), (1, 70), (-1, 167), (1, 166), (1, 82), (-1, 81), (-1, 64), (1, 63), (1, 163), (-1, 162), (1, 74), (-1, 27), (-1, 60), (1, 59)],
  .mod 2 0 [(1, 1), (-1, 85), (-1, 71), (1, 70), (-1, 167), (1, 166), (1, 82), (-1, 81), (-1, 64), (1, 63), (1, 163), (-1, 162), (1, 74), (-1, 27), (-1, 60), (1, 59)],
  .mod 2 0 [(1, 84), (-1, 83), (-1, 26), (1, 69), (-1, 165), (1, 164), (1, 80), (-1, 79), (-1, 62), (1, 61), (1, 161), (-1, 160), (1, 73), (-1, 72), (-1, 58), (1, 0)],
  .eq 0 [(-1, 1), (1, 85), (1, 74), (-1, 27), (1, 71), (-1, 70), (-1, 60), (1, 59)],
  .eq 0 [(-1, 84), (1, 83), (1, 73), (-1, 72), (1, 26), (-1, 69), (-1, 58), (1, 0)],
  .eq 0 [(-1, 1), (2, 33), (1, 24), (-2, 18), (-1, 32), (1, 0)],
  .eq 0 [(-1, 1), (2, 125), (-1, 85), (1, 60), (-2, 3), (1, 59)],
  .eq 0 [(-1, 84), (2, 9), (-1, 83), (1, 58), (-2, 120), (1, 0)],
  .mod 3 0 [(-1, 1), (1, 100), (1, 103), (-1, 97), (1, 96), (-1, 92), (-1, 95), (1, 0)],
  .mod 2 0 [(-1, 1), (1, 159), (1, 158), (-1, 46), (1, 50), (-1, 157), (-1, 156), (1, 38), (1, 113), (-1, 175), (-1, 174), (1, 105), (-1, 112), (1, 173), (1, 172), (-1, 104), (1, 119), (-1, 171), (-1, 170), (1, 111), (-1, 118), (1, 169), (1, 168), (-1, 110), (-1, 55), (1, 149), (1, 148), (-1, 43), (1, 47), (-1, 147), (-1, 146), (1, 0)],
  .mod 3 0 [(-1, 1), (1, 119), (1, 50), (-1, 118), (1, 56), (-1, 117), (-1, 48), (1, 116), (1, 115), (-1, 57), (-1, 114), (1, 49), (-1, 113), (1, 55), (1, 112), (-1, 47), (1, 46), (-1, 111), (-1, 38), (1, 110), (-1, 44), (1, 109), (1, 36), (-1, 108), (-1, 107), (1, 45), (1, 106), (-1, 37), (1, 105), (-1, 43), (-1, 104), (1, 0)],
  .eq 0 [(1, 1), (-1, 3), (-1, 9), (1, 0)],
  .eq 0 [(-1, 1), (2, 31), (1, 26), (-2, 21), (-1, 27), (1, 0)],
  .mod 2 0 [(1, 1), (-1, 145), (-1, 141), (1, 85), (-1, 144), (1, 9), (1, 103), (-1, 140), (-1, 100), (1, 137), (1, 133), (-1, 132), (1, 60), (-1, 136), (-1, 97), (1, 59)],
  .mod 2 0 [(1, 84), (-1, 96), (-1, 139), (1, 83), (-1, 143), (1, 142), (1, 138), (-1, 95), (-1, 135), (1, 92), (1, 3), (-1, 131), (1, 58), (-1, 134), (-1, 130), (1, 0)],
  .eq 0 [(1, 1), (-2, 125), (1, 85), (-1, 82), (2, 185), (-1, 81), (-1, 64), (2, 183), (-1, 63), (1, 60), (-2, 3), (1, 59)],
  .eq 0 [(1, 84), (-2, 9), (1, 83), (-1, 80), (2, 184), (-1, 79), (-1, 62), (2, 182), (-1, 61), (1, 58), (-2, 120), (1, 0)],
  .eq 0 [(1, 1), (-2, 181), (1, 85), (-1, 82), (2, 179), (-1, 81), (-1, 64), (2, 32), (-1, 63), (1, 60), (-2, 177), (1, 59)],
  .eq 0 [(1, 84), (-2, 180), (1, 83), (-1, 80), (2, 24), (-1, 79), (-1, 62), (2, 178), (-1, 61), (1, 58), (-2, 176), (1, 0)],
  .eq 0 [(-1, 1), (2, 89), (1, 24), (-2, 86), (-1, 32), (1, 0)],
  .eq 0 [(1, 1), (-2, 129), (-1, 24), (2, 128), (0, 89), (0, 86), (2, 127), (-2, 126), (-1, 32), (1, 0)],
  .mod 2 0 [(-1, 1), (1, 8), (1, 9), (-1, 7), (1, 4), (-1, 3), (-1, 2), (1, 0)],
  .mod 3 0 [(1, 1), (-1, 57), (-1, 56), (1, 55), (-1, 50), (1, 49), (1, 48), (-1, 47), (-1, 46), (1, 45), (1, 44), (-1, 43), (1, 38), (-1, 37), (-1, 36), (1, 0)],
  .mod 3 0 [(-1, 1), (2, 125), (-1, 85), (1, 60), (-2, 3), (1, 59)],
  .mod 3 0 [(-1, 84), (2, 9), (-1, 83), (1, 58), (-2, 120), (1, 0)],
  .eq 0 [(-1, 1), (1, 85), (1, 82), (-1, 81), (1, 64), (-1, 63), (-1, 60), (1, 59)],
  .eq 0 [(-1, 84), (1, 83), (1, 80), (-1, 79), (1, 62), (-1, 61), (-1, 58), (1, 0)],
  .eq 0 [(1, 1), (-1, 32), (-1, 24), (1, 0)],
  .mod 2 0 [(1, 1), (-2, 129), (-1, 24), (2, 128), (0, 89), (0, 86), (2, 127), (-2, 126), (-1, 32), (1, 0)],
  .mod 2 0 [(-1, 1), (0, 89), (1, 201), (-1, 55), (1, 200), (-1, 199), (-1, 24), (0, 86), (1, 198), (-1, 197), (-1, 9), (1, 196), (-1, 50), (1, 195), (1, 194), (-1, 47), (1, 46), (-1, 193), (-1, 192), (1, 43), (-1, 191), (1, 3), (1, 190), (-1, 189), (1, 32), (1, 188), (-1, 187), (1, 38), (-1, 186), (1, 0)],
  .mod 2 0 [(1, 1), (-1, 27), (-1, 26), (1, 0)], .mod 3 0 [(1, 1), (-1, 85), (-1, 60), (1, 59)],
  .mod 3 0 [(1, 84), (-1, 83), (-1, 58), (1, 0)]]

theorem level1Conditions_eq : level1.conditions = level1Conditions := by
  decide +kernel

/-- A tree that refutes the value 0 of class 2. -/
def level1Tree2 : Tree :=
  .chain [(112, false, 182), (155, false, 252), (171, false, 282), (170, false, 278), (119, false,
  193), (158, false, 259), (84, false, 137), (154, false, 249), (152, false, 245), (26, false, 31),
  (27, true, 383), (72, true, 32), (37, true, 113), (147, true, 51), (59, true, 237), (114, false,
  185), (48, false, 68), (80, false, 127), (82, false, 134), (8, false, 9), (7, false, 337), (9,
  false, 346), (3, true, 364), (120, true, 4), (83, false, 360), (58, true, 385), (73, true, 357),
  (69, false, 357), (121, false, 195), (122, false, 199), (125, false, 205), (85, false, 359), (60,
  true, 384), (31, false, 39), (21, false, 365), (62, false, 93), (79, false, 379), (61, false,
  379), (187, false, 307), (182, false, 298), (183, false, 300), (193, false, 319), (64, false, 99),
  (81, false, 378), (63, false, 378), (178, false, 289), (32, false, 41), (24, true, 380), (194,
  true, 28)] (.leaf 320)

/-- A tree that refutes the value 1 of class 8. -/
def level1Tree8 : Tree :=
  .chain [(7, true, 337), (4, true, 337), (9, false, 346), (3, true, 374), (120, true, 4), (84,
  false, 360), (83, false, 360), (58, true, 385), (139, false, 223), (125, false, 206), (85, false,
  359), (60, true, 384), (5, true, 8), (6, true, 347), (114, true, 7), (116, true, 186), (49, true,
  188), (153, true, 70), (27, true, 247), (26, false, 383), (41, true, 6), (18, true, 56), (111,
  true, 10), (109, true, 181), (45, true, 177), (63, true, 64), (61, true, 97), (21, true, 179),
  (31, true, 365), (81, true, 38), (82, true, 378), (64, true, 378), (193, true, 99), (32, true,
  318), (24, false, 380), (179, false, 291), (80, false, 131), (79, false, 379), (164, false, 267),
  (166, false, 273), (77, false, 124), (33, false, 43)] (.leaf 358)

/-- A tree that refutes the value 0 of class 10. -/
def level1Tree10 : Tree :=
  .chain [(197, false, 325), (181, false, 295), (89, false, 149), (129, false, 211), (182, false,
  296), (188, false, 309), (142, false, 231), (9, false, 11), (3, true, 364), (120, true, 4), (83,
  false, 360), (58, true, 385), (139, false, 223), (125, false, 206), (85, false, 359), (60, true,
  384), (177, true, 92), (7, false, 346), (111, false, 178), (171, false, 281), (170, false, 278),
  (71, false, 112), (183, false, 300), (193, false, 319), (64, false, 99), (78, false, 125), (121,
  false, 197), (26, false, 30), (27, true, 383), (74, true, 356), (70, false, 356), (73, true, 118),
  (126, true, 115), (62, false, 96), (127, false, 207), (128, true, 373), (86, true, 209), (24,
  true, 372), (32, false, 381), (194, true, 28), (79, true, 320), (80, true, 379), (61, false, 379),
  (75, false, 120), (77, false, 123), (63, false, 97), (179, true, 131), (82, true, 370), (81, true,
  378), (67, true, 132), (68, true, 336), (66, true, 104)] (.leaf 100)

/-- A tree that refutes the value 1 of class 17. -/
def level1Tree17 : Tree :=
  .chain [(190, true, 16), (86, true, 311), (126, true, 144), (185, true, 15), (199, true, 306),
  (133, true, 328), (3, true, 213), (9, false, 364), (125, false, 204), (85, false, 359), (60, true,
  384), (136, true, 91), (120, true, 217), (83, false, 360), (58, true, 385), (184, true, 305),
  (194, true, 302), (79, true, 320), (124, true, 304), (27, true, 202), (26, false, 383), (73, true,
  357), (69, false, 357), (70, false, 108), (129, false, 210), (81, true, 303), (128, true, 14),
  (127, false, 373), (89, false, 148), (24, true, 372), (32, false, 381), (193, false, 318), (64,
  false, 99), (82, true, 378), (63, false, 378), (178, false, 289), (62, false, 95), (80, true,
  379), (61, false, 379), (75, false, 120), (77, false, 123)] (.leaf 13)

/-- A tree that refutes the value 0 of class 18. -/
def level1Tree18 : Tree :=
  .chain [(33, false, 358), (24, false, 358), (32, true, 380), (178, true, 41), (187, true, 290),
  (61, true, 307), (63, true, 289), (179, false, 291), (200, false, 330), (82, false, 135), (80,
  false, 131), (66, false, 101), (161, false, 264), (163, false, 266), (64, false, 98), (62, false,
  94)] (.node 3 (.chain [(9, false, 364), (125, false, 204), (85, false, 359), (60, true, 384),
  (136, true, 91), (120, true, 217), (83, false, 360), (58, true, 385)] (.leaf 379)) (.chain [(9,
  true, 364), (83, true, 360), (58, false, 385), (148, false, 238), (55, false, 83), (89, false,
  147), (86, false, 372), (38, false, 52), (157, false, 256), (85, false, 142), (60, true, 384)]
  (.leaf 378)))

/-- A tree that refutes the value 0 of class 19. -/
def level1Tree19 : Tree :=
  .chain [(105, false, 166), (175, false, 286), (174, false, 284), (152, false, 246), (26, false,
  31), (27, true, 383), (40, false, 55), (52, false, 76), (33, false, 42), (24, true, 358), (32,
  false, 380), (29, false, 34), (22, false, 20), (34, true, 348), (28, true, 45)] (.leaf 33)

/-- A tree that refutes the value 0 of class 24. -/
def level1Tree24 : Tree :=
  .chain [(32, true, 380), (178, true, 41), (187, true, 290), (61, true, 307), (63, true, 289), (33,
  true, 358), (77, true, 43), (166, true, 124), (164, true, 273), (79, true, 267), (81, true, 271),
  (179, false, 291), (200, false, 330), (82, false, 135), (80, false, 131)] (.node 3 (.chain [(9,
  false, 364), (125, false, 204), (85, false, 359), (60, true, 384), (136, true, 91), (120, true,
  217), (83, false, 360), (58, true, 385)] (.leaf 379)) (.chain [(9, true, 364), (83, true, 360),
  (58, false, 385), (148, false, 238), (55, false, 83), (89, false, 147), (86, false, 372), (38,
  false, 52), (157, false, 256), (85, false, 142), (60, true, 384)] (.leaf 378)))

/-- A tree that refutes the value 1 of class 35. -/
def level1Tree35 : Tree :=
  .chain [(25, true, 49), (34, true, 29), (22, false, 348), (23, false, 22)] (.leaf 48)

/-- A tree that refutes the value 0 of class 36. -/
def level1Tree36 : Tree :=
  .chain [(196, false, 321), (188, false, 310), (142, false, 231), (9, false, 11), (3, true, 364),
  (120, true, 4), (83, false, 360), (58, true, 385), (73, true, 357), (69, false, 357), (121, false,
  195), (122, false, 199), (125, false, 205), (85, false, 359), (60, true, 384), (74, true, 356),
  (70, false, 356), (152, false, 244), (49, true, 117), (153, true, 70), (44, false, 61), (55,
  false, 84), (57, false, 87), (151, false, 242), (157, false, 258), (156, false, 255), (50, false,
  74), (200, false, 329), (82, false, 135), (81, false, 378), (63, false, 378), (178, false, 289),
  (62, false, 95), (80, true, 379), (61, false, 379), (187, false, 307), (43, false, 59), (48,
  false, 345), (45, false, 345), (38, false, 375), (155, false, 250), (154, false, 249), (150,
  false, 351), (66, false, 103)] (.leaf 128)

/-- A tree that refutes the value 0 of class 38. -/
def level1Tree38 : Tree :=
  .chain [(191, false, 313), (200, false, 332), (82, false, 135), (139, false, 225), (125, false,
  206), (188, false, 308), (142, false, 231), (9, false, 11), (3, true, 364), (85, false, 359), (60,
  true, 384), (58, true, 89), (83, false, 385), (81, false, 378), (63, false, 378), (178, false,
  289), (62, false, 95), (80, true, 379), (179, true, 131)] (.leaf 292)

/-- A tree that refutes the value 0 of class 39. -/
def level1Tree39 : Tree :=
  .chain [(161, false, 263), (62, false, 94), (44, false, 60), (51, false, 75), (55, false, 82),
  (57, false, 87), (53, false, 79), (54, false, 81), (52, false, 78), (41, true, 339), (42, false,
  57), (40, false, 335), (43, false, 58), (45, false, 63), (50, true, 335), (49, true, 345), (48,
  true, 375)] (.leaf 335)

/-- A tree that refutes the value 0 of class 41. -/
def level1Tree41 : Tree :=
  .chain [(52, true, 339)] (.leaf 77)

/-- A tree that refutes the value 1 of class 44. -/
def level1Tree44 : Tree :=
  .chain [(148, true, 62), (149, true, 239), (43, true, 240), (187, true, 59), (61, true, 307), (58,
  true, 238), (83, false, 385), (142, false, 228), (9, false, 11), (3, true, 364), (125, false,
  204), (85, false, 359), (60, true, 384), (74, true, 356), (70, false, 356), (152, false, 244),
  (73, true, 118), (153, true, 116), (49, true, 117), (80, true, 379), (62, true, 379), (178, true,
  95), (63, true, 289), (82, true, 378), (81, false, 378), (166, false, 271), (77, false, 124),
  (155, false, 251), (154, false, 249), (57, false, 88), (50, false, 72), (55, false, 345), (48,
  false, 345), (45, false, 375), (157, true, 351), (156, true, 351), (151, false, 351), (150, false,
  352)] (.leaf 254)

/-- A tree that refutes the value 0 of class 49. -/
def level1Tree49 : Tree :=
  .chain [(157, false, 257), (156, false, 255), (50, false, 74), (200, false, 329), (82, false,
  135), (85, false, 142), (60, true, 384), (136, true, 91), (120, true, 217), (133, true, 90), (3,
  true, 213), (9, false, 364), (83, false, 360), (58, true, 385), (73, true, 357), (153, true, 116),
  (81, false, 378), (63, false, 378), (178, false, 289), (62, false, 95), (80, true, 379), (61,
  false, 379), (187, false, 307), (196, false, 324), (55, false, 84), (57, false, 87), (43, false,
  59), (149, false, 240), (155, false, 253), (154, false, 249), (45, false, 351), (48, true, 375),
  (150, true, 69), (151, true, 241), (148, false, 352)] (.leaf 351)

/-- A tree that refutes the value 1 of class 55. -/
def level1Tree55 : Tree :=
  .chain [(199, true, 85), (133, true, 328), (3, true, 213), (9, false, 364), (125, false, 204),
  (85, false, 359), (60, true, 384), (136, true, 91), (120, true, 217), (83, false, 360), (58, true,
  385), (196, true, 84), (187, true, 324), (61, true, 307), (80, true, 379), (62, true, 379), (178,
  true, 95), (63, true, 289), (82, true, 378), (81, false, 378), (185, false, 303), (200, false,
  331)] (.leaf 135)

/-- A tree that refutes the value 1 of class 62. -/
def level1Tree62 : Tree :=
  .chain [(178, true, 95), (63, true, 289), (161, true, 94), (66, true, 264), (73, true, 102), (58,
  true, 114), (83, false, 385), (142, false, 228), (9, false, 11), (3, true, 364), (125, false,
  204), (85, false, 359), (60, true, 384), (82, true, 378), (81, false, 378), (185, false, 303),
  (200, false, 331)] (.leaf 135)

/-- A tree that refutes the value 0 of class 67. -/
def level1Tree67 : Tree :=
  .chain [(168, false, 275), (118, false, 191), (80, false, 130), (162, false, 265), (166, false,
  272), (77, false, 124), (70, false, 109), (85, false, 138), (60, true, 384), (136, true, 91),
  (120, true, 217), (133, true, 90), (3, true, 213), (9, false, 364), (83, false, 360), (58, true,
  385)] (.leaf 379)

/-- A tree that refutes the value 0 of class 81. -/
def level1Tree81 : Tree :=
  .chain [(179, false, 292), (80, false, 131), (166, false, 271), (77, false, 124), (70, false,
  109), (85, false, 138), (60, true, 384), (136, true, 91), (120, true, 217), (133, true, 90), (3,
  true, 213), (9, false, 364), (83, false, 360), (58, true, 385)] (.leaf 379)

/-- A tree that refutes the value 0 of class 87. -/
def level1Tree87 : Tree :=
  .chain [(88, true, 338)] (.leaf 146)

/-- A tree that refutes the value 0 of class 90. -/
def level1Tree90 : Tree :=
  .chain [(196, false, 322), (188, false, 310), (142, false, 231), (9, false, 11), (3, true, 364),
  (120, true, 4), (83, false, 360), (58, true, 385), (80, true, 379), (98, true, 129)] (.leaf 155)

/-- A tree that refutes the value 1 of class 94. -/
def level1Tree94 : Tree :=
  .chain [(93, true, 152), (92, true, 150), (63, true, 151), (61, true, 97)] (.node 3 (.chain [(9,
  false, 364), (125, false, 204), (85, false, 359), (60, true, 384), (136, true, 91), (120, true,
  217), (83, false, 360), (58, true, 385)] (.leaf 379)) (.chain [(9, true, 364), (83, true, 360),
  (58, false, 385), (135, false, 215), (100, false, 158), (103, true, 341), (95, false, 361), (140,
  false, 226), (85, false, 141), (60, true, 384)] (.leaf 378)))

/-- A tree that refutes the value 0 of class 98. -/
def level1Tree98 : Tree :=
  .chain [(99, false, 156), (103, false, 161), (80, false, 129), (82, false, 134)] (.node 3 (.chain
  [(9, false, 364), (125, false, 204), (85, false, 359), (60, true, 384), (136, true, 91), (120,
  true, 217), (83, false, 360), (58, true, 385)] (.leaf 379)) (.chain [(9, true, 364), (83, true,
  360), (58, false, 385), (135, false, 215), (100, false, 158), (95, false, 341), (140, false, 226),
  (85, false, 141), (60, true, 384)] (.leaf 378)))

/-- A tree that refutes the value 1 of class 105. -/
def level1Tree105 : Tree :=
  .chain [(195, true, 171), (172, true, 170), (118, true, 169), (168, true, 191), (169, true, 276),
  (116, true, 190), (63, true, 168), (61, true, 97), (43, true, 167), (187, true, 59)] (.node 34
  (.chain [(22, false, 348), (178, false, 288), (192, false, 317), (171, false, 279)] (.node 3
  (.chain [(9, false, 364), (125, false, 204), (85, false, 359), (60, true, 384), (136, true, 91),
  (120, true, 217), (83, false, 360), (58, true, 385)] (.leaf 379)) (.chain [(9, true, 364), (83,
  true, 360), (58, false, 385), (148, false, 238), (174, false, 283), (154, false, 248), (143,
  false, 232), (144, false, 235), (135, false, 215), (100, false, 158), (73, false, 114), (74,
  false, 118), (68, false, 105), (82, false, 133), (85, true, 378), (60, false, 384), (125, false,
  376), (70, true, 356), (151, true, 110), (69, true, 108), (157, true, 142), (140, true, 141), (95,
  true, 226), (103, true, 341), (92, false, 361), (137, false, 219), (111, false, 180), (138, true,
  163), (112, true, 162), (132, true, 140), (131, true, 212), (185, false, 368), (200, false, 331),
  (66, false, 102), (80, false, 128), (120, true, 377), (184, true, 369), (182, true, 369), (123,
  true, 297), (121, true, 344), (134, true, 196), (142, true, 11), (139, false, 367), (141, false,
  227), (136, true, 349), (133, false, 366), (199, false, 328), (191, false, 314), (188, true, 231),
  (196, true, 310), (50, false, 382)] (.node 48 (.chain [(45, false, 375), (155, false, 250), (109,
  false, 177), (107, false, 175), (114, false, 363), (175, false, 287), (156, false, 351), (149,
  false, 362), (150, false, 352)] (.leaf 351)) (.chain [(45, true, 375), (114, true, 342), (109,
  false, 342), (107, true, 363)] (.leaf 175)))))) (.chain [(22, true, 348), (29, true, 20), (25,
  false, 29)] (.node 3 (.chain [(9, false, 364), (125, false, 204), (85, false, 359), (60, true,
  384), (136, true, 91), (120, true, 217), (83, false, 360), (58, true, 385)] (.leaf 379)) (.chain
  [(9, true, 364), (83, true, 360), (58, false, 385), (148, false, 238), (174, false, 283), (154,
  false, 248), (143, false, 232), (144, false, 235), (135, false, 215), (100, false, 158), (101,
  false, 159), (73, false, 114), (74, false, 118), (68, false, 105), (82, false, 133), (85, true,
  378), (60, false, 384), (125, false, 376), (70, true, 356), (151, true, 110), (69, true, 108),
  (91, true, 107), (99, true, 340), (93, false, 340), (171, false, 280), (157, true, 142), (140,
  true, 141), (95, true, 226), (103, true, 341), (92, false, 361), (137, false, 219), (111, false,
  180), (138, true, 163), (112, true, 162), (132, true, 140), (131, true, 212), (185, false, 368),
  (200, false, 331), (66, false, 102), (80, false, 128), (120, true, 377), (184, true, 369), (182,
  true, 369), (123, true, 297), (121, true, 344), (134, true, 196), (142, true, 11), (139, false,
  367), (141, false, 227), (136, true, 349), (133, false, 366), (199, false, 328), (191, false,
  314), (188, true, 231), (196, true, 310)] (.node 31 (.chain [(21, true, 365), (28, true, 19), (20,
  true, 37), (30, true, 334), (23, true, 334), (114, true, 24)] (.node 180 (.chain [(48, true, 294)]
  (.node 50 (.chain [(45, true, 375), (109, false, 342), (107, true, 363)] (.leaf 175)) (.chain
  [(45, false, 375), (109, false, 177), (107, false, 175)] (.leaf 363)))) (.chain [(178, false,
  371), (192, false, 317), (50, false, 382)] (.node 48 (.chain [(45, false, 375), (109, false, 177),
  (107, false, 175)] (.leaf 363)) (.chain [(45, true, 375), (109, false, 342), (107, true, 363)]
  (.leaf 175)))))) (.chain [(21, false, 365), (192, false, 315), (50, false, 382), (107, false,
  173), (30, false, 36), (23, false, 23), (28, false, 334), (20, false, 334), (175, false, 285),
  (109, false, 176)] (.node 48 (.chain [(45, false, 375), (155, false, 250), (156, false, 351),
  (149, false, 362), (150, false, 352)] (.leaf 351)) (.chain [(45, true, 375), (114, false, 363)]
  (.leaf 363)))))))))

/-- A tree that refutes the value 1 of class 109. -/
def level1Tree109 : Tree :=
  .chain [(45, true, 177), (63, true, 64), (61, true, 97), (43, true, 63)] (.node 34 (.node 50
  (.chain [(48, true, 375), (114, true, 68), (116, true, 186), (112, true, 185), (118, true, 342),
  (111, true, 363), (92, true, 180), (7, true, 178), (4, false, 337), (9, true, 346), (3, false,
  374), (125, false, 359), (85, true, 359), (60, false, 384), (100, false, 157), (103, true, 341),
  (95, false, 361), (83, false, 136), (58, true, 385)] (.leaf 379)) (.chain [(48, false, 375), (80,
  false, 127), (83, true, 379), (58, false, 385), (135, false, 215), (100, false, 158), (73, false,
  114), (74, false, 118), (68, false, 105), (82, false, 133), (85, true, 378), (140, true, 141),
  (95, true, 226), (103, true, 341), (92, false, 361), (111, false, 180), (112, true, 162), (118,
  true, 342), (116, false, 342), (114, true, 363)] (.leaf 186))) (.node 50 (.chain [(48, true, 375),
  (114, true, 68), (116, true, 186), (112, true, 185), (118, true, 342), (111, true, 363), (92,
  true, 180), (7, true, 178), (4, false, 337), (9, true, 346), (3, false, 374), (125, false, 359),
  (85, true, 359), (60, false, 384), (100, false, 157), (103, true, 341), (95, false, 361), (83,
  false, 136), (58, true, 385)] (.leaf 379)) (.chain [(48, false, 375), (80, false, 127), (83, true,
  379), (58, false, 385), (135, false, 215), (100, false, 158), (73, false, 114), (74, false, 118),
  (68, false, 105), (82, false, 133), (85, true, 378), (140, true, 141), (95, true, 226), (103,
  true, 341), (92, false, 361), (111, false, 180), (112, true, 162), (118, true, 342), (116, false,
  342), (114, true, 363)] (.leaf 186))))

/-- A tree that refutes the value 0 of class 112. -/
def level1Tree112 : Tree :=
  .chain [(114, false, 185), (48, false, 68), (80, false, 127), (103, false, 162), (4, false, 5),
  (7, true, 337), (9, true, 346), (3, false, 374), (125, false, 359), (85, true, 359), (60, false,
  384), (100, false, 157), (95, false, 341), (83, false, 136), (58, true, 385)] (.leaf 379)

/-- A tree that refutes the value 0 of class 114. -/
def level1Tree114 : Tree :=
  .chain [(48, false, 68), (50, false, 71)] (.node 34 (.node 45 (.chain [(43, true, 375), (118,
  true, 342), (116, false, 363)] (.leaf 190)) (.chain [(43, false, 375), (118, true, 342), (116,
  false, 363)] (.leaf 190))) (.node 45 (.chain [(43, true, 375), (118, true, 342), (116, false,
  363)] (.leaf 190)) (.chain [(43, false, 375), (118, true, 342), (116, false, 363)] (.leaf 190))))

/-- A tree that refutes the value 0 of class 118. -/
def level1Tree118 : Tree :=
  .chain [(192, false, 316), (80, false, 130), (82, false, 134), (50, false, 73), (200, false, 329)]
  (.node 34 (.chain [(179, true, 47), (195, true, 293)] (.node 3 (.chain [(9, false, 364), (125,
  false, 204), (85, false, 359), (60, true, 384), (136, true, 91), (120, true, 217), (83, false,
  360), (58, true, 385)] (.leaf 379)) (.chain [(9, true, 364), (83, true, 360), (58, false, 385),
  (143, false, 232), (144, false, 235), (135, false, 215), (100, false, 158), (73, false, 114), (60,
  false, 89), (85, true, 384), (140, true, 141), (95, true, 226), (103, true, 341), (92, false,
  361), (137, false, 219), (138, true, 163), (132, true, 140), (131, true, 212), (70, true, 138),
  (77, true, 109), (75, true, 123), (61, true, 120), (69, true, 108), (120, true, 377), (184, true,
  369), (182, true, 369), (187, true, 298), (123, true, 297), (121, true, 344), (134, true, 196),
  (142, true, 11), (139, false, 367), (141, false, 227), (136, true, 349), (133, false, 366), (199,
  false, 328), (191, false, 314), (188, true, 231), (196, true, 310), (43, true, 382)] (.node 48
  (.chain [(45, false, 375)] (.leaf 363)) (.chain [(45, true, 375)] (.leaf 363)))))) (.node 3
  (.chain [(9, false, 364), (125, false, 204), (85, false, 359), (60, true, 384), (136, true, 91),
  (120, true, 217), (83, false, 360), (58, true, 385)] (.leaf 379)) (.chain [(9, true, 364), (83,
  true, 360), (58, false, 385), (143, false, 232), (144, false, 235), (135, false, 215), (100,
  false, 158), (73, false, 114), (60, false, 89), (85, true, 384), (140, true, 141), (95, true,
  226), (103, true, 341), (92, false, 361), (137, false, 219), (138, true, 163), (132, true, 140),
  (131, true, 212), (70, true, 138), (77, true, 109), (75, true, 123), (61, true, 120), (63, true,
  122), (69, true, 108), (120, true, 377), (184, true, 369), (182, true, 369), (187, true, 298),
  (123, true, 297), (121, true, 344), (134, true, 196), (142, true, 11), (139, false, 367), (141,
  false, 227), (136, true, 349), (133, false, 366), (199, false, 328), (191, false, 314), (188,
  true, 231), (196, true, 310)] (.node 31 (.chain [(195, true, 40), (43, true, 382)] (.node 48
  (.chain [(45, false, 375)] (.leaf 363)) (.chain [(45, true, 375)] (.leaf 363)))) (.node 179
  (.chain [(195, true, 293), (43, true, 382)] (.node 48 (.chain [(45, false, 375)] (.leaf 363))
  (.chain [(45, true, 375)] (.leaf 363)))) (.chain [(177, false, 370), (45, false, 65)] (.node 48
  (.chain [(43, true, 375)] (.leaf 363)) (.chain [(43, false, 375)] (.leaf 363)))))))))

/-- A tree that refutes the value 0 of class 120. -/
def level1Tree120 : Tree :=
  .chain [(9, false, 360), (3, true, 364), (83, true, 360), (58, false, 385), (73, false, 114), (66,
  false, 102), (80, false, 128), (60, false, 89), (85, true, 384), (70, true, 138), (77, true, 109),
  (75, true, 123), (61, true, 120), (125, true, 376), (122, true, 205), (185, true, 201), (184,
  true, 305), (183, true, 200), (182, true, 300)] (.leaf 369)

/-- A tree that refutes the value 1 of class 122. -/
def level1Tree122 : Tree :=
  .chain [(185, true, 201), (199, true, 306), (133, true, 328), (3, true, 213), (9, false, 364),
  (83, false, 360), (58, true, 385), (80, true, 379), (61, false, 379), (75, false, 120), (77,
  false, 123), (70, false, 109), (85, false, 138), (60, true, 384), (82, true, 378), (68, true,
  133), (74, true, 105), (124, true, 119), (125, false, 376)] (.leaf 343)

/-- A tree that refutes the value 0 of class 123. -/
def level1Tree123 : Tree :=
  .chain [(184, false, 301), (121, false, 198), (9, false, 344), (3, true, 364), (85, false, 359),
  (60, true, 384), (58, true, 89), (83, false, 385), (80, true, 379), (61, false, 379), (187, false,
  307), (182, false, 298)] (.leaf 369)

/-- A tree that refutes the value 0 of class 132. -/
def level1Tree132 : Tree :=
  .chain [(137, false, 220), (135, false, 216), (100, false, 158), (133, false, 214), (199, false,
  328), (191, false, 314), (139, false, 225), (141, false, 227), (60, false, 90), (85, true, 384),
  (140, true, 141), (95, true, 226), (103, true, 341), (83, true, 139), (58, false, 385), (9, true,
  377), (142, true, 11), (188, true, 231), (196, true, 310), (136, true, 323)] (.leaf 366)

/-- A tree that refutes the value 0 of class 134. -/
def level1Tree134 : Tree :=
  .chain [(136, false, 218), (196, false, 323), (188, false, 310), (142, false, 231), (143, false,
  233), (9, false, 11), (3, true, 364), (85, false, 359), (60, true, 384), (58, true, 89), (83,
  false, 385), (139, false, 223), (137, false, 221), (135, false, 216), (138, false, 350), (95,
  true, 350), (92, false, 367), (103, false, 163), (100, true, 361)] (.leaf 158)

/-- A tree that refutes the value 0 of class 136. -/
def level1Tree136 : Tree :=
  .chain [(196, false, 323), (188, false, 310), (142, false, 231), (9, false, 11), (3, true, 364),
  (85, false, 359), (60, true, 384), (133, true, 90), (58, true, 89), (83, false, 385), (139, false,
  223), (141, false, 227), (137, false, 221), (135, false, 216), (100, false, 158), (103, false,
  349), (140, true, 366), (95, true, 226), (92, false, 361)] (.leaf 361)

/-- A tree that refutes the value 1 of class 139. -/
def level1Tree139 : Tree :=
  .chain [(191, true, 225), (199, true, 314), (133, true, 328), (3, true, 213), (9, false, 364),
  (83, false, 360), (58, true, 385), (80, true, 379), (61, false, 379), (187, false, 307), (196,
  false, 324), (188, false, 310), (142, false, 231), (143, false, 233), (138, true, 224), (140,
  true, 222), (95, true, 226), (135, false, 350), (92, true, 367), (100, false, 158), (103, false,
  361)] (.leaf 361)

/-- A tree that refutes the value 1 of class 143. -/
def level1Tree143 : Tree :=
  .chain [(142, true, 233), (140, true, 230), (95, true, 226), (83, true, 228), (58, false, 385),
  (135, false, 215), (100, false, 158), (103, true, 341), (92, false, 361), (138, true, 163), (60,
  false, 89), (85, true, 384), (3, false, 376)] (.leaf 367)

/-- A tree that refutes the value 1 of class 148. -/
def level1Tree148 : Tree :=
  .chain [(149, true, 239), (43, true, 240), (58, true, 238), (83, false, 385), (142, false, 228),
  (9, false, 11), (3, true, 364), (85, false, 359), (60, true, 384), (82, true, 378), (63, false,
  378), (45, false, 64), (50, false, 345), (48, true, 375)] (.leaf 363)

/-- A tree that refutes the value 0 of class 151. -/
def level1Tree151 : Tree :=
  .chain [(157, false, 258), (156, false, 255), (50, false, 74), (85, false, 142), (60, true, 384),
  (133, true, 90), (3, true, 213), (9, false, 364), (83, false, 360), (58, true, 385), (80, true,
  379), (61, false, 379), (187, false, 307), (43, false, 59), (149, true, 362), (48, false, 345),
  (45, false, 375), (155, false, 250), (150, true, 352)] (.leaf 351)

/-- A tree that refutes the value 0 of class 157. -/
def level1Tree157 : Tree :=
  .chain [(156, false, 255), (50, false, 74), (85, false, 142), (60, true, 384), (133, true, 90),
  (3, true, 213), (9, false, 364), (83, false, 360), (58, true, 385), (80, true, 379), (61, false,
  379), (187, false, 307), (43, false, 59), (149, true, 362), (155, true, 351), (45, false, 351),
  (48, false, 375), (150, true, 352)] (.leaf 351)

/-- A tree that refutes the value 0 of class 160. -/
def level1Tree160 : Tree :=
  .chain [(164, false, 268), (166, false, 273), (77, false, 124), (70, false, 109), (85, false,
  138), (60, true, 384), (133, true, 90), (3, true, 213), (9, false, 364), (83, false, 360), (58,
  true, 385), (80, true, 379), (61, false, 379), (75, false, 120), (69, false, 106), (63, false,
  97), (66, true, 128), (73, true, 102), (82, true, 378), (68, true, 133), (74, true, 105), (34,
  false, 46), (22, true, 348), (162, true, 21), (167, false, 353), (163, true, 354), (161, true,
  266), (165, true, 355)] (.leaf 269)

/-- A tree that refutes the value 1 of class 161. -/
def level1Tree161 : Tree :=
  .chain [(66, true, 264), (73, true, 102), (58, true, 114), (83, false, 385), (142, false, 228),
  (9, false, 11), (3, true, 364), (85, false, 359), (60, true, 384), (82, true, 378), (80, true,
  134), (61, false, 379), (75, false, 120), (69, false, 106), (28, true, 262), (22, true, 261), (34,
  false, 348), (165, false, 269), (164, false, 355), (166, false, 273), (23, false, 25), (25, false,
  29), (29, true, 20)] (.node 6 (.node 31 (.chain [(21, true, 365), (30, true, 334), (20, false,
  334)] (.leaf 35)) (.chain [(21, false, 365), (30, false, 36)] (.leaf 334))) (.node 31 (.chain
  [(21, true, 365), (30, true, 334), (20, false, 334)] (.leaf 35)) (.chain [(21, false, 365), (30,
  false, 36)] (.leaf 334))))

/-- A tree that refutes the value 0 of class 162. -/
def level1Tree162 : Tree :=
  .chain [(166, false, 272), (34, false, 46), (22, true, 348)] (.leaf 21)

/-- A tree that refutes the value 0 of class 164. -/
def level1Tree164 : Tree :=
  .chain [(166, false, 273), (77, false, 124), (70, false, 109), (85, false, 138), (60, true, 384),
  (133, true, 90), (3, true, 213), (9, false, 364), (83, false, 360), (58, true, 385), (80, true,
  379), (61, false, 379), (75, false, 120), (69, false, 106), (66, true, 128), (73, true, 102)]
  (.leaf 355)

/-- A tree that refutes the value 0 of class 166. -/
def level1Tree166 : Tree :=
  .chain [(77, false, 124), (70, false, 109), (85, false, 138), (60, true, 384), (133, true, 90),
  (3, true, 213), (9, false, 364), (83, false, 360), (58, true, 385), (80, true, 379), (61, false,
  379), (63, false, 97), (82, true, 378), (68, true, 133), (74, true, 105)] (.leaf 354)

/-- A tree that refutes the value 1 of class 183. -/
def level1Tree183 : Tree :=
  .chain [(182, true, 300), (187, true, 298), (61, true, 307), (124, true, 299), (133, true, 203),
  (3, true, 213), (9, false, 364), (83, false, 360), (58, true, 385)] (.leaf 379)

/-- A tree that refutes the value 0 of class 184. -/
def level1Tree184 : Tree :=
  .chain [(185, false, 305), (200, false, 331), (82, false, 135), (121, false, 198), (142, false,
  229), (9, false, 11), (3, true, 364), (85, true, 368), (60, false, 384)] (.leaf 376)

/-- The forced values `(class, value, tree)`, in the order in which `checkAll` proves
them. -/
def level1Trees : List (Nat × Bool × Tree) :=
  [(1, false, .leaf 1), (0, true, .leaf 0), (2, true, level1Tree2), (104, true, .leaf 3),
  (147, true, .leaf 165), (59, true, .leaf 237), (97, true, .leaf 164), (130, true, .leaf 154),
  (37, true, .leaf 2), (8, false, level1Tree8), (119, false, .leaf 192), (158, false, .leaf 259),
  (84, false, .leaf 137), (96, false, .leaf 153), (145, false, .leaf 236), (56, false, .leaf 86),
  (10, true, level1Tree10), (72, true, .leaf 12), (17, false, level1Tree17), (71, false, .leaf 111),
  (18, true, level1Tree18), (126, true, .leaf 17), (19, true, level1Tree19), (27, true, .leaf 18),
  (26, false, .leaf 383), (24, true, level1Tree24), (32, false, .leaf 380), (197, false, .leaf 326),
  (181, false, .leaf 295), (198, false, .leaf 327), (89, false, .leaf 149), (129, false, .leaf 211),
  (46, false, .leaf 66), (159, false, .leaf 260), (193, false, .leaf 318), (64, false, .leaf 99),
  (78, false, .leaf 125), (170, false, .leaf 277), (127, false, .leaf 208), (33, false, .leaf 44),
  (128, true, .leaf 373), (86, true, .leaf 209), (189, true, .leaf 145), (47, true, .leaf 143),
  (146, true, .leaf 67), (194, true, .leaf 28), (79, true, .leaf 320), (65, true, .leaf 126),
  (190, true, .leaf 27), (176, true, .leaf 312), (173, true, .leaf 26), (35, false, level1Tree35),
  (36, true, level1Tree36), (106, true, .leaf 50), (108, true, .leaf 172), (38, true, level1Tree38),
  (186, true, .leaf 54), (110, true, .leaf 53), (39, true, level1Tree39), (41, true, level1Tree41),
  (52, false, .leaf 339), (54, false, .leaf 80), (115, false, .leaf 187), (44, false, level1Tree44),
  (152, false, .leaf 243), (49, true, level1Tree49), (153, true, .leaf 70),
  (55, false, level1Tree55), (201, false, .leaf 333), (113, false, .leaf 184),
  (57, false, .leaf 87), (117, false, .leaf 189), (62, false, level1Tree62), (76, false, .leaf 121),
  (67, true, level1Tree67), (81, true, level1Tree81), (87, true, level1Tree87),
  (88, false, .leaf 338), (90, true, level1Tree90), (94, false, level1Tree94),
  (102, false, .leaf 160), (98, true, level1Tree98), (105, false, level1Tree105),
  (175, false, .leaf 286), (174, false, .leaf 284), (107, false, .leaf 174),
  (109, false, level1Tree109), (111, false, .leaf 181), (171, false, .leaf 281),
  (112, true, level1Tree112), (172, true, .leaf 183), (114, true, level1Tree114),
  (116, true, .leaf 186), (118, true, level1Tree118), (168, true, .leaf 191),
  (169, true, .leaf 276), (120, true, level1Tree120), (131, true, .leaf 194),
  (122, false, level1Tree122), (125, false, .leaf 205), (144, false, .leaf 234),
  (123, true, level1Tree123), (132, true, level1Tree132), (134, true, level1Tree134),
  (136, true, level1Tree136), (139, false, level1Tree139), (141, false, .leaf 227),
  (143, false, level1Tree143), (148, false, level1Tree148), (154, false, .leaf 248),
  (151, true, level1Tree151), (157, true, level1Tree157), (160, true, level1Tree160),
  (161, false, level1Tree161), (165, false, .leaf 270), (167, false, .leaf 274),
  (163, false, .leaf 266), (162, true, level1Tree162), (164, true, level1Tree164),
  (166, true, level1Tree166), (183, false, level1Tree183), (184, true, level1Tree184)]

/-- The trees pass the test. -/
theorem level1_checked : checkAll level1Conditions level1Trees = true := by
  decide +kernel


theorem level1Decided_eq :
    level1Decided = level1Trees.map fun e => (level1.reps.getD e.1 0, e.2.1) := by
  decide +kernel

/-- One solution of the conditions: the value of every class. -/
def level1Solution : List Bool :=
  [true, false, true, true, true, true, true, false, false, false, true, true, true, true, true,
  true, false, false, true, true, true, true, true, true, true, false, false, true, true, true,
  true, true, false, false, false, false, true, true, true, true, true, true, true, false, false,
  false, false, true, true, true, true, true, false, true, false, false, false, false, true, true,
  true, false, false, false, false, true, true, true, true, false, false, false, true, true, true,
  false, false, false, false, true, true, true, true, false, false, false, true, true, false, false,
  true, true, true, true, false, true, false, true, true, true, true, true, false, true, true,
  false, true, false, true, false, true, false, true, false, true, false, true, false, true, false,
  true, false, false, true, true, false, true, false, true, false, true, true, true, true, true,
  true, true, true, true, false, true, false, false, false, false, false, true, true, false, false,
  true, true, false, true, false, false, true, true, false, false, true, false, true, false, true,
  false, true, false, true, true, false, false, true, true, false, false, true, true, false, true,
  false, false, false, false, true, true, true, false, false, true, true, true, false, false, true,
  true, false, false, false, true, true, false]

/-- The conditions have a solution, so the forced values do not come from
contradictory conditions. -/
theorem level1_satisfiable : Sat level1Conditions (valuesOf level1Solution) :=
  sat_of_test (by decide +kernel)

end TruthMines.Results.Evasiveness10Vertices
