"""Finite hypotheses for the optima with eight ternary coordinates."""

from sections import verify


if __name__ == "__main__":
    verify(2, 8, 7, 9, 7, "nine-rows-distance-seven.txt",
           13, 1188, {4: 2, 5: 9, 6: 1})
    verify(4, 8, 8, 11, 6, "eleven-rows-distance-eight.txt",
           598, 240, {3: 1, 4: 3, 5: 2})
    verify(4, 8, 8, 10, 7, "ten-rows-distance-eight.txt",
           1373, 11135, {4: 28, 5: 389, 6: 191})
