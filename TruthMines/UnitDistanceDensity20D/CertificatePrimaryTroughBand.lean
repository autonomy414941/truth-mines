import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificatePrimaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
primary spectral trough `[1445552 / 65536, 2288186 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certPrimaryTroughBandStart : Nat := 1445552

def certPrimaryTroughBandEnd : Nat := 2288186

private def certPrimaryTroughBandEntrySteps : List Nat := [
  13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17,
  17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19,
  19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20,
  20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 22, 22, 22, 22
]

private def certPrimaryTroughBandEntryMidSteps : List Nat := [
  22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23,
  23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25,
  25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27,
  27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29,
  29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31,
  31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33,
  33, 33, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 36, 36,
  36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38,
  39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41,
  42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 45,
  45, 45, 45, 45, 46, 46, 46, 46, 47, 47, 47, 47, 47, 48, 48, 48,
  48, 49, 49, 49, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 52, 52,
  52, 52, 53, 53, 53, 53, 54
]

private def certPrimaryTroughBandInitialSteps : List Nat := [
  54, 54, 54, 55, 55, 55, 55, 56, 56, 56, 56, 57, 57, 57, 58, 58,
  58, 58, 59, 59, 59, 59, 60, 60, 60, 61, 61, 61, 61, 62, 62, 62,
  63, 63, 63, 64, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67,
  68, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72,
  73, 73, 73, 74, 74, 74, 75, 75, 76, 76, 76, 77, 77, 77, 78, 78,
  78, 79, 79, 79, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 84, 84,
  84, 85, 85, 86, 86, 86, 87, 87, 88, 88, 88, 89, 89, 90, 90, 90,
  91, 91, 92, 92, 92, 93, 93, 94, 94, 95, 95, 95, 96, 96, 97, 97,
  98, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 103, 104, 104,
  105, 105, 106, 106, 107, 107, 108, 108, 109, 109, 110, 110, 110, 111, 111, 112,
  112, 113, 113, 114, 114, 115, 115, 116, 116, 117, 117, 118, 118, 119, 119, 120,
  120, 121, 121, 122, 123, 123, 124, 124, 125, 125, 126, 126, 127, 127, 128, 128,
  129, 129, 130, 130, 131, 132, 132, 133
]

private def certPrimaryTroughBandInitialMidSteps : List Nat := [
  133, 134, 134, 135, 135, 136, 136, 137, 138, 138, 139, 139, 140, 140, 141, 142,
  142, 143, 143, 144, 144, 145, 146, 146, 147, 147, 148, 148, 149, 150, 150, 151,
  151, 152, 152, 153, 154, 154, 155, 155, 156, 157, 157, 158, 158, 159, 159, 160,
  161, 161, 162, 162, 163, 164, 164, 165, 165, 166, 167, 167, 168, 168, 169, 170,
  170, 171, 171, 172, 173, 173, 174, 174, 175, 176, 176, 177, 177, 178, 179, 179,
  180, 180, 181, 182, 182, 183, 183, 184, 184, 185, 186, 186, 187, 187, 188, 189,
  189, 190, 190, 191, 192, 192, 193, 193, 194, 194, 195, 196, 196, 197, 197, 198,
  198, 199, 200, 200, 201, 201, 202, 202, 203, 204, 204, 205, 205, 206, 206, 207,
  207, 208, 208, 209, 210, 210, 211, 211, 212, 212, 213, 213, 214, 214, 215, 215,
  216, 216, 217, 217, 218, 218, 219, 219, 220, 220, 221, 221, 222, 222, 223, 223,
  224, 224, 225, 225, 226, 226, 226, 227, 227, 228, 228, 229, 229, 229, 230, 230,
  231, 231, 232, 232, 232, 233, 233, 234, 234, 234, 235, 235, 236, 236, 236, 237,
  237, 237, 238, 238, 238, 239, 239
]

private def certPrimaryTroughBandLowerSteps : List Nat := [
  239, 240, 240, 240, 241, 241, 241, 242, 242, 242, 243, 243, 243, 243, 244, 244,
  244, 245, 245, 245, 245, 246, 246, 246, 246, 247, 247, 247, 247, 248, 248, 248,
  248, 248, 249, 249, 249, 249, 249, 250, 250, 250, 250, 250, 250, 251, 251, 251,
  251, 251, 251, 252, 252, 252, 252, 252, 252, 252, 252, 253, 253, 253, 253, 253,
  253, 253, 253, 253, 253, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254,
  254, 254, 254, 254, 254, 254, 254, 254, 254, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254,
  254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254,
  254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254,
  254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 254,
  254, 254, 254, 254, 254, 254, 254, 254, 254, 254, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 256, 256, 256
]

private def certPrimaryTroughBandLowerMidSteps : List Nat := [
  256, 256, 256, 256, 256, 257, 257, 257, 257, 257, 257, 258, 258, 258, 258, 258,
  258, 259, 259, 259, 259, 260, 260, 260, 260, 260, 261, 261, 261, 262, 262, 262,
  262, 263, 263, 263, 264, 264, 264, 265, 265, 265, 266, 266, 266, 267, 267, 268,
  268, 268, 269, 269, 270, 270, 271, 271, 271, 272, 272, 273, 273, 274, 274, 275,
  275, 276, 277, 277, 278, 278, 279, 279, 280, 281, 281, 282, 282, 283, 284, 284,
  285, 286, 286, 287, 288, 288, 289, 290, 291, 291, 292, 293, 294, 294, 295, 296,
  297, 298, 298, 299, 300, 301, 302, 303, 304, 305, 305, 306, 307, 308, 309, 310,
  311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 325, 326, 327,
  328, 329, 330, 331, 332, 334, 335, 336, 337, 338, 340, 341, 342, 343, 345, 346,
  347, 349, 350, 351, 353, 354, 355, 357, 358, 359, 361, 362, 363, 365, 366, 368,
  369, 371, 372, 374, 375, 376, 378, 379, 381, 382, 384, 385, 387, 389, 390, 392,
  393, 395, 396, 398, 400, 401, 403, 404, 406, 408, 409, 411, 412, 414, 416, 417,
  419, 421, 422, 424, 426, 427, 429
]

private def certPrimaryTroughBandCentralSteps : List Nat := [
  431, 432, 434, 436, 437, 439, 441, 442, 444, 446, 447, 449, 451, 452, 454, 456,
  457, 459, 461, 462, 464, 466, 467, 469, 471, 472, 474, 475, 477, 479, 480, 482,
  483, 485, 487, 488, 490, 491, 493, 494, 496, 497, 499, 500, 501, 503, 504, 506,
  507, 508, 510, 511, 512, 514, 515, 516, 518, 519, 520, 521, 522, 523, 525, 526,
  527, 528, 529, 530, 531, 532, 533, 534, 535, 535, 536, 537, 538, 539, 539, 540,
  541, 541, 542, 543, 543, 544, 544, 545, 545, 545, 546, 546, 546, 547, 547, 547,
  547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 546, 546, 546, 546, 545,
  545, 544, 544, 543, 543, 542, 542, 541, 540, 540, 539, 538, 537, 537, 536, 535,
  534, 533, 532, 531, 530, 529, 528, 526, 525, 524, 523, 522, 520, 519, 518, 516,
  515, 513, 512, 510, 509, 507, 506, 504, 503, 501, 499, 498, 496, 494, 493, 491,
  489, 487, 485, 483, 482, 480, 478, 476, 474, 472, 470, 468, 466, 464, 462, 460,
  458, 456, 454, 452, 449, 447, 445, 443, 441, 439, 437, 434, 432, 430, 428, 426,
  423, 421, 419, 417, 414, 412, 410
]

private def certPrimaryTroughBandCentralMidSteps : List Nat := [
  408, 405, 403, 401, 399, 396, 394, 392, 389, 387, 385, 383, 380, 378, 376, 373,
  371, 369, 367, 364, 362, 360, 358, 355, 353, 351, 349, 346, 344, 342, 340, 337,
  335, 333, 331, 328, 326, 324, 322, 320, 318, 315, 313, 311, 309, 307, 305, 302,
  300, 298, 296, 294, 292, 290, 288, 286, 284, 282, 280, 278, 276, 274, 272, 270,
  268, 266, 264, 262, 260, 258, 256, 254, 252, 250, 248, 247, 245, 243, 241, 239,
  237, 236, 234, 232, 230, 229, 227, 225, 223, 222, 220, 218, 217, 215, 213, 212,
  210, 208, 207, 205, 203, 202, 200, 199, 197, 196, 194, 192, 191, 189, 188, 186,
  185, 184, 182, 181, 179, 178, 176, 175, 174, 172, 171, 169, 168, 167, 165, 164,
  163, 161, 160, 159, 158, 156, 155, 154, 152, 151, 150, 149, 148, 146, 145, 144,
  143, 142, 141, 139, 138, 137, 136, 135, 134, 133, 132, 131, 129, 128, 127, 126,
  125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 114, 113, 112, 111,
  110, 109, 108, 107, 106, 105, 105, 104, 103, 102, 101, 100, 99, 99, 98, 97,
  96, 95, 95, 94, 93, 92, 92, 91
]

private def certPrimaryTroughBandUpperMidSteps : List Nat := [
  90, 89, 89, 88, 87, 86, 86, 85, 84, 84, 83, 82, 82, 81, 80, 80,
  79, 78, 78, 77, 76, 76, 75, 74, 74, 73, 73, 72, 71, 71, 70, 70,
  69, 69, 68, 68, 67, 66, 66, 65, 65, 64, 64, 63, 63, 62, 62, 61,
  61, 60, 60, 59, 59, 58, 58, 57, 57, 56, 56, 56, 55, 55, 54, 54,
  53, 53, 52, 52, 52, 51, 51, 50, 50, 50, 49, 49, 48, 48, 48, 47,
  47, 47, 46, 46, 45, 45, 45, 44, 44, 44, 43, 43, 43, 42, 42, 42,
  41, 41, 41, 41, 40, 40, 40, 39, 39, 39, 38, 38, 38, 38, 37, 37,
  37, 36, 36, 36, 36, 35, 35, 35, 35, 34, 34, 34, 34, 33, 33, 33,
  33, 33, 32, 32, 32, 32, 31, 31, 31, 31, 31, 30, 30, 30, 30, 29,
  29, 29, 29, 29, 29, 28, 28, 28, 28, 28, 27, 27, 27, 27, 27, 27,
  26, 26, 26, 26, 26, 26, 26, 25, 25, 25, 25, 25, 25, 24, 24, 24,
  24, 24, 24, 24, 23, 23, 23, 23, 23, 23, 23, 23, 23, 22, 22, 22,
  22, 22, 22, 22, 22, 22, 22
]

private def certPrimaryTroughBandUpperSteps : List Nat := [
  21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20, 20, 20, 20,
  20, 20, 20, 20, 20, 20, 20, 20, 20, 19, 20, 19, 19, 19, 19, 19,
  19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19,
  19, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 19, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19,
  19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20,
  20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21,
  21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22,
  22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24,
  24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26,
  26, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29,
  29, 30, 30, 30, 30, 30, 31, 31
]

private def certPrimaryTroughBandOuterSteps : List Nat := [
  31, 31, 31, 32, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 35,
  35, 35, 35, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 39, 39,
  39, 40, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44,
  44, 45, 45, 45, 46, 46, 47, 47, 47, 48, 48, 48, 49, 49, 50, 50,
  50, 51, 51, 52, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57,
  57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65,
  65, 66, 67, 67, 68, 68, 69, 69, 70, 71, 71, 72, 72, 73, 74, 74,
  75, 75, 76, 77, 77, 78, 79, 79, 80, 81, 81, 82, 83, 83, 84, 85,
  86, 86, 87, 88, 88, 89, 90, 91, 91, 92, 93, 94, 95, 95, 96, 97,
  98, 99, 99, 100, 101, 102, 103, 104, 105, 106, 106, 107, 108, 109, 110, 111,
  112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
  128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 145,
  147, 148, 149, 150, 152, 153, 154
]

private def certPrimaryTroughBandFinalSteps : List Nat := [
  155, 157, 158, 159, 161, 162, 163, 165, 166, 168, 169, 170, 172, 173, 175, 176,
  178, 179, 181, 182, 184, 185, 187, 188, 190, 191, 193, 195, 196, 198, 199, 201,
  203, 204, 206, 208, 209, 211, 213, 215, 216, 218, 220, 222, 224, 225, 227, 229,
  231, 233, 235, 237, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260,
  262, 264, 266, 269, 271, 273, 275, 277, 279, 281, 284, 286, 288, 290, 292, 295,
  297, 299, 301, 304, 306, 308, 311, 313, 315, 318, 320, 323, 325, 327, 330, 332,
  335, 337, 340, 342, 344, 347, 349, 352, 354, 357, 360, 362, 365, 367, 370, 372,
  375, 377, 380, 383, 385, 388, 390, 393, 396, 398, 401, 404, 406, 409, 412, 414,
  417, 420, 422, 425, 428, 430, 433, 435, 438, 441, 443, 446, 449, 451, 454, 457,
  459, 462, 465, 467, 470, 472, 475, 478, 480, 483, 485, 488, 490, 493, 496, 498,
  501, 503, 506, 508, 510, 513, 515, 518, 520, 522, 525, 527, 529, 532, 534, 536,
  538, 541, 543, 545, 547, 549, 551, 553, 555, 557, 559, 561, 563, 565, 567, 569,
  571, 572, 574, 576, 577, 579, 581, 582
]
def certPrimaryTroughBandSteps : List Nat :=
  certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandInitialMidSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandCentralMidSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps ++ certPrimaryTroughBandOuterSteps ++ certPrimaryTroughBandFinalSteps

private theorem certPrimaryTroughBand_entry_valid :
    checkBandChain20D cert20DGlobal 1445552 1451924 certPrimaryTroughBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 1451924 1465900 certPrimaryTroughBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_initial_valid :
    checkBandChain20D cert20DGlobal 1465900 1501216 certPrimaryTroughBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 1501216 1576592 certPrimaryTroughBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lower_valid :
    checkBandChain20D cert20DGlobal 1576592 1677432 certPrimaryTroughBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 1677432 1802562 certPrimaryTroughBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_central_valid :
    checkBandChain20D cert20DGlobal 1802562 2001524 certPrimaryTroughBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 2001524 2089650 certPrimaryTroughBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 2089650 2107782 certPrimaryTroughBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_upper_valid :
    checkBandChain20D cert20DGlobal 2107782 2116284 certPrimaryTroughBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_outer_valid :
    checkBandChain20D cert20DGlobal 2116284 2146348 certPrimaryTroughBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_final_valid :
    checkBandChain20D cert20DGlobal 2146348 2288186 certPrimaryTroughBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certPrimaryTroughBand_valid :
    checkBandChain20D cert20DGlobal certPrimaryTroughBandStart certPrimaryTroughBandEnd certPrimaryTroughBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 1445552 2146348 2288186
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandInitialMidSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandCentralMidSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps ++ certPrimaryTroughBandOuterSteps) certPrimaryTroughBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 1445552 2116284 2146348
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandInitialMidSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandCentralMidSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps) certPrimaryTroughBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 1445552 2107782 2116284
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandInitialMidSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandCentralMidSteps ++ certPrimaryTroughBandUpperMidSteps) certPrimaryTroughBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 1445552 2089650 2107782
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandInitialMidSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandCentralMidSteps) certPrimaryTroughBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 1445552 2001524 2089650
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandInitialMidSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps) certPrimaryTroughBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 1445552 1802562 2001524
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandInitialMidSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps) certPrimaryTroughBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 1445552 1677432 1802562
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandInitialMidSteps ++ certPrimaryTroughBandLowerSteps) certPrimaryTroughBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 1445552 1576592 1677432
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandInitialMidSteps) certPrimaryTroughBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 1445552 1501216 1576592
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps ++ certPrimaryTroughBandInitialSteps) certPrimaryTroughBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 1445552 1465900 1501216
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandEntryMidSteps) certPrimaryTroughBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 1445552 1451924 1465900
    (certPrimaryTroughBandEntrySteps) certPrimaryTroughBandEntryMidSteps
    certPrimaryTroughBand_entry_valid certPrimaryTroughBand_entrymid_valid) certPrimaryTroughBand_initial_valid) certPrimaryTroughBand_initialmid_valid) certPrimaryTroughBand_lower_valid) certPrimaryTroughBand_lowermid_valid) certPrimaryTroughBand_central_valid) certPrimaryTroughBand_centralmid_valid) certPrimaryTroughBand_uppermid_valid) certPrimaryTroughBand_upper_valid) certPrimaryTroughBand_outer_valid) certPrimaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity20D
