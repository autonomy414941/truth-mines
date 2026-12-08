"""Replay finite controls for the skipped-episode obstruction note."""

from collections import deque
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


UNIT = (0, 1, 2)
ROTATION = (1, 2, 0)
SWAP = (1, 0, 2)
ALPHABET = "abc"


def multiply(left, right):
    return tuple(right[x] for x in left)


def letter_value(letter):
    return ROTATION if letter == "a" else SWAP


def true_value(word):
    value = UNIT
    for letter in word:
        value = multiply(value, letter_value(letter))
    return value


EMPTY_VIEW = (UNIT,) * len(ALPHABET)


def views_of_letter(letter):
    return tuple(UNIT if letter == erased else letter_value(letter) for erased in ALPHABET)


def multiply_views(left, right):
    return tuple(multiply(a, b) for a, b in zip(left, right))


def all_view_walk():
    # A positive walk visits each reachable view and returns to the identity.
    paths = {EMPTY_VIEW: ""}
    queue = deque([EMPTY_VIEW])
    while queue:
        view = queue.popleft()
        for letter in ALPHABET:
            target = multiply_views(view, views_of_letter(letter))
            if target not in paths:
                paths[target] = paths[view] + letter
                queue.append(target)
    inverse = {"a": "aa", "b": "b", "c": "c"}
    word = "".join(path + "".join(inverse[x] for x in reversed(path)) for path in paths.values())
    return word, len(paths)


def cut_summary(word):
    suffix = [EMPTY_VIEW] * (len(word) + 1)
    for i in reversed(range(len(word))):
        suffix[i] = multiply_views(views_of_letter(word[i]), suffix[i + 1])
    prefix = EMPTY_VIEW
    cuts = {(prefix, suffix[0])}
    for i, letter in enumerate(word):
        prefix = multiply_views(prefix, views_of_letter(letter))
        cuts.add((prefix, suffix[i + 1]))
    return prefix, cuts


def bracket(left, right):
    # S_3 has exponent six, so a fifth power represents the inverse.
    return left * 5 + right * 5 + left + right


def projection_control():
    padding, view_count = all_view_walk()
    mixed = bracket(bracket("a", "b"), "c")
    require(true_value(padding) == UNIT, "closed walk changed the true product")
    require(true_value(padding + mixed) == ROTATION, "mixed commutator collapsed")
    view, cuts = cut_summary(padding)
    require(view == EMPTY_VIEW and len(cuts) == view_count, "incomplete walk")
    require(cut_summary(padding + mixed) == (view, cuts), "an erased view distinguished the words")
    require(cut_summary(padding + "a") != (view, cuts), "control letter was invisible")
    return view_count


def periodic_control():
    count = 0
    for length in range(1, 5):
        for letters in product("ab", repeat=length):
            for copies in (1, 2, 3):
                episode = "".join(letters) * copies
                for i in range(len(episode) + 1):
                    for j in range(i % length, len(episode) + 1, length):
                        splice = episode[:i] + episode[j:]
                        require((episode * 2).startswith(splice), "same-phase splice failed")
                        require((splice == episode) == (i == j), "wrong episode boundary")
                        count += 1
        distinct = "abcd"[:length] * 2
        for i, j in product(range(length), repeat=2):
            splice = distinct[:i] + distinct[j:]
            require((distinct * 2).startswith(splice) == (i == j), "sharpness control failed")
    return count


def clock_control():
    for period, tags, needs_three in [(7, (0, 1, 3), True), (2, (0, 1), False)]:
        bad = {(a - b) % period for a in tags for b in tags if a != b}
        good = set(range(period)) - bad
        require(good == {0}, "clock has unexpected good phases")
        triple = {(a - b + c) % period for a, b, c in product(bad, repeat=3)}
        require((good <= triple) == needs_three, "three-tag threshold control failed")


if __name__ == "__main__":
    views = projection_control()
    splices = periodic_control()
    clock_control()
    print(f"PASS: {views} distinct joint erased views at cuts, {splices} periodic splices, and both clock controls")
