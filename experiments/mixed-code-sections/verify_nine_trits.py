"""Finite hypotheses for the optima with nine ternary coordinates."""

from sections import verify


if __name__ == "__main__":
    verify(4, 9, 9, 8, 7, "eight-rows-distance-nine.txt",
           73, 57441, {3: 10, 4: 3044, 5: 482, 6: 3})
