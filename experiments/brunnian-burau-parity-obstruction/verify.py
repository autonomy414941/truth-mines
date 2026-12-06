"""Check the explicit Brunnian braid in the parity obstruction."""

import argparse
from fractions import Fraction


def inverse(word):
    return tuple(-letter for letter in reversed(word))


def commutator(first, second):
    return first + second + inverse(first) + inverse(second)


def point_push(i):
    prefix = tuple(range(3, i, -1))
    return prefix + (i, i) + inverse(prefix)


def forget(word, strand):
    """Erase the strand with the given initial position, counted from one."""
    position = strand
    result = []
    for letter in word:
        i = abs(letter)
        if position == i:
            position += 1
        elif position == i + 1:
            position -= 1
        else:
            index = i - (position < i)
            result.append(index if letter > 0 else -index)
    if position != strand:
        raise ValueError("The witness is not pure.")
    return tuple(result)


def freely_reduce(word):
    result = []
    for letter in word:
        if result and result[-1] == -letter:
            result.pop()
        else:
            result.append(letter)
    return tuple(result)


def burau(word, n, parameter):
    """Unreduced Burau matrix in the column convention."""
    t = Fraction(parameter)
    matrix = [[Fraction(i == j) for j in range(n)] for i in range(n)]
    for letter in word:
        i = abs(letter) - 1
        for row in matrix:
            a, b = row[i : i + 2]
            if letter > 0:
                row[i : i + 2] = ((1 - t) * a + t * b, a)
            else:
                row[i : i + 2] = (b, (a - (1 - t) * b) / t)
    return matrix


def verify(control):
    central_square = (1, 2) * 6
    brunnian_push = commutator(commutator(point_push(1), point_push(2)), point_push(3))
    if control == "trivial":
        central_square = ()
    elif control == "deletion":
        brunnian_push = point_push(1)
    elif control == "specialization":
        central_square = (1, 2) * 3
    word = commutator(central_square, brunnian_push)

    for strand in range(1, 5):
        # Some deletion words are trivial by the adjacent braid relation.
        deleted = forget(word, strand)
        if not freely_reduce(deleted):
            continue
        if artin_images(deleted, 3) != [(1,), (2,), (3,)]:
            raise ValueError(f"Deleting strand {strand} leaves a nontrivial braid.")

    if burau(word, 4, -1) != burau((), 4, -1):
        raise ValueError("The specialized matrix is nonidentity.")

    at_two = burau(word, 4, 2)
    image = tuple(row[0] - row[1] for row in at_two)
    if image == (1, -1, 0, 0):
        raise ValueError("The chosen vector does not witness nontriviality at t=2.")
    return image


def artin_images(word, n):
    """Images of the meridians under the faithful Artin action."""
    images = [(i,) for i in range(1, n + 1)]
    for letter in word:
        i = abs(letter) - 1
        a, b = images[i : i + 2]
        if letter > 0:
            images[i : i + 2] = (freely_reduce(a + b + inverse(a)), a)
        else:
            images[i : i + 2] = (b, freely_reduce(inverse(b) + a + b))
    return images


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", choices=("trivial", "deletion", "specialization"))
    args = parser.parse_args()
    try:
        image = verify(args.control)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    print("All four strand deletions are trivial and unreduced Burau at t=-1 is identity.")
    print("Reduced Burau at t=2 sends e_1-e_2 to", ", ".join(map(str, image)))


if __name__ == "__main__":
    main()
