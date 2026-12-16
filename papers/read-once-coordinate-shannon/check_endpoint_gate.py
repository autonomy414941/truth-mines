"""Exact Walsh data for the balanced cyclic monotone endpoint witness."""


def main() -> None:
    n = 12
    size = 1 << n

    def orbit(x: int) -> set[int]:
        result = set()
        while x not in result:
            result.add(x)
            x = ((x << 1) & (size - 1)) | (x >> (n - 1))
        return result

    selected = orbit(int("111000111000", 2))
    if len(selected) != 6:
        raise ValueError("period-six orbit mismatch")
    count = 0
    for x in range(size):
        if x.bit_count() != 6:
            continue
        items = orbit(x)
        if x != min(items) or len(items) != n:
            continue
        selected.update(items)
        count += 1
        if count == 38:
            break
    if len(selected) != 462 or count != 38:
        raise ValueError("not half of the middle layer")
    walsh = [1 if x.bit_count() > 6 or x in selected else -1
             for x in range(size)]
    step = 1
    while step < size:
        for x in range(size):
            if not x & step:
                a, b = walsh[x], walsh[x | step]
                walsh[x], walsh[x | step] = a + b, a - b
        step *= 2
    if walsh[0] != 0 or abs(walsh[1]) != 924 or abs(walsh[3]) != 152:
        raise ValueError("wrong mean, singleton or pair coefficient")
    if sum(abs(walsh[t] * walsh[t | 1]) for t in range(0, size, 2)) != 2796416:
        raise ValueError("wrong pairing proxy")
    print("Balanced cyclic gate: exact orbit counts and integer Walsh data passed")


if __name__ == "__main__":
    main()
